module

public import Poly.Basic

@[expose] public section

/-! Reindexing, refining and regrouping exact covers. Regrouping uses
points off all seams. The interior of a union can contain extra points. -/
noncomputable section
namespace Poly
open Set Hepta

variable {ι κ : Type*} {T : Set ℂ} {A : ι → Set ℂ} {B : ι → κ → Set ℂ}

theorem Tiling.sub (h : Tiling T A) (i : ι) : A i ⊆ T :=
  h.cover ▸ subset_iUnion A i

theorem Tiling.bind (h : Tiling T A) (g : ∀ i, Tiling (A i) (B i)) :
    Tiling T (fun ij : ι × κ => B ij.1 ij.2) := by
  constructor
  · rw [iUnion_prod']
    exact (iUnion_congr fun i => (g i).cover).trans h.cover
  · rintro ⟨i,j⟩ ⟨i',j'⟩ hne
    by_cases hi : i = i'
    · subst i'
      exact (g i).apart (show j ≠ j' from fun hj => hne (by rw [hj]))
    · exact (h.apart hi).mono (interior_mono ((g i).sub j)) (interior_mono ((g i').sub j'))

theorem Tiling.reindex (h : Tiling T A) (e : κ ≃ ι) : Tiling T (fun j => A (e j)) :=
  ⟨(e.surjective.iUnion_comp A).trans h.cover, fun _ _ hne => h.apart (e.injective.ne hne)⟩

/-- For thick cells, it suffices to find each old cell among equally
many new cells. Two distinct old cells cannot be the same set. -/
theorem Tiling.relabel [Fintype ι] [Fintype κ] {C : κ → Set ℂ} (h : Tiling T A)
    (ht : ∀ i, (interior (A i)).Nonempty) (hc : ∀ i, ∃ j, C j = A i)
    (he : Fintype.card ι = Fintype.card κ) : Tiling T C := by
  choose f hf using hc
  have hi : Function.Injective f := by
    intro i j hij
    by_contra hne
    obtain ⟨p,hp⟩ := ht i
    apply Set.disjoint_left.mp (h.apart hne) hp
    rwa [← hf j, ← hij, hf i]
  let e := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hi,he⟩)
  have hh : (fun j => A (e.symm j)) = C := by
    funext j
    rw [← hf (e.symm j)]
    exact congrArg C (e.apply_symm_apply j)
  exact hh ▸ h.reindex e.symm

theorem Tiling.homeo (h : Tiling T A) (f : ℂ ≃ₜ ℂ) : Tiling (f '' T) (fun i => f '' A i) := by
  constructor
  · rw [← image_iUnion, h.cover]
  · intro i j hne
    rw [← f.image_interior, ← f.image_interior, disjoint_image_iff f.injective]
    exact h.apart hne

theorem Tiling.image (h : Tiling T A) (f : Iso) : Tiling (f '' T) (fun i => f '' A i) :=
  h.homeo f.toHomeomorph

/-- Simultaneously avoid the boundaries of a countable family of closed pieces. -/
theorem dense_off_boundaries [Countable ι] (hc : ∀ i, IsClosed (A i)) :
    Dense (⋂ i, (frontier (A i))ᶜ) := by
  apply dense_iInter_of_isOpen (fun _ => isClosed_frontier.isOpen_compl)
  intro i
  rw [dense_iff_closure_eq, closure_compl, interior_frontier (hc i), compl_empty]

theorem open_hits_interior [Countable ι] (hc : ∀ i, IsClosed (A i))
    {U : Set ℂ} (ho : IsOpen U) (hu : U.Nonempty) (hs : U ⊆ ⋃ i, A i) :
    ∃ i, (U ∩ interior (A i)).Nonempty := by
  obtain ⟨x,hx,hU⟩ := (dense_off_boundaries hc).exists_mem_open ho hu
  obtain ⟨i,hi⟩ := mem_iUnion.mp (hs hU)
  refine ⟨i,x,hU,?_⟩
  by_contra h
  exact (mem_iInter.mp hx i) ⟨subset_closure hi, h⟩

theorem disjoint_interiors_iUnion [Countable ι] [Countable κ] {C : κ → Set ℂ}
    (ha : ∀ i, IsClosed (A i)) (hc : ∀ j, IsClosed (C j))
    (h : ∀ i j, Disjoint (interior (A i)) (interior (C j))) :
    Disjoint (interior (⋃ i, A i)) (interior (⋃ j, C j)) := by
  apply Set.disjoint_left.mpr
  intro x hx hy
  obtain ⟨i,hi⟩ := open_hits_interior ha (isOpen_interior.inter isOpen_interior)
    ⟨x, hx, hy⟩ (fun _ hw => interior_subset hw.1)
  obtain ⟨j,y,⟨_,hy'⟩,hz⟩ := open_hits_interior hc
    ((isOpen_interior.inter isOpen_interior).inter isOpen_interior) hi
    (fun _ hw => interior_subset hw.1.2)
  exact Set.disjoint_left.mp (h i j) hy' hz

theorem Tiling.group [Finite κ] (h : Tiling T (fun ij : ι × κ => B ij.1 ij.2))
    (hc : ∀ i j, IsClosed (B i j)) : Tiling T (fun i => ⋃ j, B i j) := by
  constructor
  · exact (iUnion_prod' (fun ij : ι × κ => B ij.1 ij.2)).symm.trans h.cover
  · intro i i' hi
    exact disjoint_interiors_iUnion (hc i) (hc i') fun j j' =>
      h.apart (show (i,j) ≠ (i',j') from fun he => hi (congrArg Prod.fst he))

theorem region_iUnion [Finite ι] (h : ∀ i, Region (A i)) : Region (⋃ i, A i) := by
  choose K hf hc he using h
  refine ⟨⋃ i, K i, finite_iUnion hf, ?_, ?_⟩
  · intro C hC
    obtain ⟨i,hi⟩ := mem_iUnion.mp hC
    exact hc i C hi
  · rw [sUnion_iUnion]
    exact iUnion_congr he

theorem region_cell (h : Cell T) : Region T :=
  ⟨{T}, finite_singleton _, by simpa only [mem_singleton_iff, forall_eq], (sUnion_singleton _).symm⟩

theorem region_union {S : Set ℂ} (h : Region S) (g : Region T) : Region (S ∪ T) := by
  obtain ⟨K,hf,hk,rfl⟩ := h
  obtain ⟨L,hl,hc,rfl⟩ := g
  exact ⟨K ∪ L, hf.union hl, fun C hm => hm.elim (hk C) (hc C), (sUnion_union K L).symm⟩

theorem splits_of_tiling {n k : ℕ} [Fintype ι] {P : Set ℂ} (f : ι → Iso)
    (hp : Region P) (ht : (interior P).Nonempty)
    (h : Tiling (frame n 1) (fun i => f i '' P))
    (hk : Fintype.card ι = k) : Splits n k := by
  let e := (Fintype.equivFinOfCardEq hk).symm
  exact ⟨⟨P, fun i => f (e i), hp, ht, (h.reindex e).cover, (h.reindex e).apart⟩⟩

theorem splits_of_cells {n k : ℕ} [Fintype ι] [Finite κ] [Nonempty κ]
    (f : ι → Iso) (C : κ → Set ℂ) (hc : ∀ j, Cell (C j))
    (h : Tiling (frame n 1) (fun ij : ι × κ => f ij.1 '' C ij.2))
    (hk : Fintype.card ι = k) : Splits n k := by
  obtain ⟨j⟩ := ‹Nonempty κ›
  apply splits_of_tiling f (region_iUnion fun j => region_cell (hc j))
    ((hc j).thick.mono (interior_mono (subset_iUnion C j))) _ hk
  simp_rw [image_iUnion]
  exact Tiling.group (B := fun i j => f i '' C j) h
    (fun i j => ((region_cell (hc j)).image (f i)).closed)

end Poly
