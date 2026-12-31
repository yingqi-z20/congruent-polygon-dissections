module

public import Poly.SectorLiftMotion

@[expose] public section

/-!
Exact one-fold coverage in the reference triangle is equivalent to a
tiling in the plane. Only points away from all local boundaries are
used for counting. Closedness and density recover the whole polygon.
-/
noncomputable section
namespace Poly.Lift
open Set Hepta

variable {ι : Type*} {d : ℕ} {T : Template} {A : ι → Move}

def Tiles (d : ℕ) (T : Template) (A : ι → Move) : Prop :=
  Tiling (frame (2*d) 1) (fun i => action (2*d) (A i) '' piece (2*d) T)

def Clean (T : Template) (A : ι → Move) (p : Point) : Prop :=
  ∀ i l, p ∈ patch T (A i) l → p ∈ interior (patch T (A i) l)

theorem clean_dense [Finite ι] (T : Template) (A : ι → Move) :
    Dense {p | Clean T A p} := by
  let S (q : ι × Label) := patch T (A q.1) q.2
  have hd : Dense (⋂ q, (frontier (S q))ᶜ) := by
    apply dense_iInter_of_isOpen (fun _ => isClosed_frontier.isOpen_compl)
    intro q
    rw [dense_iff_closure_eq, closure_compl, interior_frontier (patch_closed T _ _), compl_empty]
  exact hd.mono fun p hp i l h => by
    by_contra h'
    exact (mem_iInter.mp hp (i,l)) ⟨subset_closure h,h'⟩

def Hit (d : ℕ) (T : Template) (A : ι → Move) (s : ℕ) (p : Point) (q : ι × Label) : Prop :=
  slot d (A q.1) q.2 ≡ s [MOD 2*d] ∧ p ∈ patch T (A q.1) q.2

def Balanced (d : ℕ) (T : Template) (A : ι → Move) : Prop :=
  ∀ s p, p ∈ interior triangle → Clean T A p → ∃! q, Hit d T A s p q

theorem image_piece (n : ℕ) (T : Template) (m : Move) :
    action n m '' piece n T = ⋃ l, action n m '' (mark n l '' T.E l) :=
  image_iUnion

theorem mark_sub_sec (hd : 2 ≤ d) (ha : Legal T A) (j : ι) (l : Label)
    (i : Fin (2*d)) (h : slot d (A j) l ≡ i.val + 1 [MOD 2*d]) :
    action (2*d) (A j) '' (mark (2*d) l '' T.E l) ⊆ sec (2*d) i := by
  rw [image_mark hd _ _ _ _ h, ← sec_image (by omega : 3 ≤ 2*d) i]
  exact image_mono (ha j l)

theorem mark_cover_subset (hd : 2 ≤ d) (ha : Legal T A) (j : ι) :
    action (2*d) (A j) '' piece (2*d) T ⊆ frame (2*d) 1 := by
  rw [image_piece]
  apply iUnion_subset
  intro l
  obtain ⟨i,hi⟩ := slot_exists hd (slot d (A j) l)
  exact (mark_sub_sec hd ha j l i hi).trans (sec_sub_frame (by omega) i)

theorem sec_forced {n : ℕ} (hn : 3 ≤ n) {i j : Fin n} {z : ℂ}
    (hi : z ∈ interior (sec n i)) (hj : z ∈ sec n j) : i = j := by
  by_contra h
  have hc := sector_cell hn j
  have hz : z ∈ closure (interior (sec n j)) := by
    rw [hc.body.convex.closure_interior_eq_closure_of_nonempty_interior hc.thick]
    exact subset_closure hj
  obtain ⟨_,ha,hb⟩ := mem_closure_iff.mp hz _ isOpen_interior hi
  exact disjoint_left.mp (sector_apart hn h) ha hb

theorem chart_interior {n : ℕ} (hn : 3 ≤ n) (i : Fin n) (p : Point) :
    secEquiv hn i p ∈ interior (sec n i) ↔ p ∈ interior triangle := by
  rw [secEquiv_mem_interior_sec, triangle, sec_ref_interior]
  rfl

/-- Any two hits at a clean point are interiors of the corresponding
whole pieces, even if there are seams within one label. -/
theorem interior_of_hit (hd : 2 ≤ d) {s : ℕ} {p : Point} {q : ι × Label}
    (hc : Clean T A p) (hq : Hit d T A s p q) (i : Fin (2*d))
    (hi : s ≡ i.val + 1 [MOD 2*d]) :
    secEquiv (by omega : 3 ≤ 2*d) i p ∈
      interior (action (2*d) (A q.1) '' piece (2*d) T) := by
  rw [image_piece]
  apply interior_mono (subset_iUnion _ q.2)
  rw [image_mark hd _ _ _ _ (hq.1.trans hi)]
  let e := (secEquiv (by omega : 3 ≤ 2*d) i).toHomeomorph
  change e p ∈ interior (e '' patch T (A q.1) q.2)
  rw [← e.image_interior, e.injective.mem_set_image]
  exact hc _ _ hq.2

theorem balanced_of_tiles (hd : 2 ≤ d) (ha : Legal T A) (ht : Tiles d T A) :
    Balanced d T A := by
  intro s p hp hc
  obtain ⟨i,hi⟩ := slot_exists hd s
  have hn : 3 ≤ 2*d := by omega
  have hz := (chart_interior hn i p).mpr hp
  have hz' := sec_sub_frame hn i (interior_subset hz)
  rw [← ht.cover] at hz'
  obtain ⟨j,hj⟩ := mem_iUnion.mp hz'
  rw [image_piece] at hj
  obtain ⟨l,hl⟩ := mem_iUnion.mp hj
  obtain ⟨i',hi'⟩ := slot_exists hd (slot d (A j) l)
  have he := sec_forced hn hz (mark_sub_sec hd ha j l i' hi' hl)
  subst i'
  rw [image_mark hd _ _ _ _ hi', (secEquiv hn i).injective.mem_set_image] at hl
  have h₀ : Hit d T A s p (j,l) := ⟨hi'.trans hi.symm,hl⟩
  refine ⟨(j,l), h₀, ?_⟩
  rintro ⟨j',l'⟩ h'
  have hj : j' = j := by
    by_contra hne
    exact disjoint_left.mp (ht.apart hne)
      (interior_of_hit hd hc h' i hi) (interior_of_hit hd hc h₀ i hi)
  subst j'
  exact Prod.ext rfl (slot_injective hd (A j) (h'.1.trans h₀.1.symm))

private theorem cover_of_balanced [Finite ι] (hd : 2 ≤ d) (ha : Legal T A)
    (hb : Balanced d T A) :
    (⋃ j, action (2*d) (A j) '' piece (2*d) T) = frame (2*d) 1 := by
  let C := ⋃ j, action (2*d) (A j) '' piece (2*d) T
  have hn : 3 ≤ 2*d := by omega
  have hcl : IsClosed C :=
    isClosed_iUnion_of_finite fun j => ((piece_region hn T).image (action (2*d) (A j))).closed
  refine Subset.antisymm (iUnion_subset (mark_cover_subset hd ha)) ?_
  rw [← sector_cover hn]
  apply iUnion_subset
  intro i
  have hs : interior (sec (2*d) i) ⊆ C := by
    intro z hz
    by_contra h
    let U := interior (sec (2*d) i) ∩ Cᶜ
    have ho : IsOpen U := isOpen_interior.inter hcl.isOpen_compl
    obtain ⟨p,hp⟩ := (secEquiv hn i).surjective z
    obtain ⟨w,hw,hw'⟩ := (clean_dense T A).exists_mem_open
      (ho.preimage (secEquiv hn i).continuous) ⟨p, by rw [mem_preimage,hp]; exact ⟨hz,h⟩⟩
    obtain ⟨q,hq⟩ := (hb (i.val+1) w ((chart_interior hn i w).mp hw'.1) hw).exists
    exact hw'.2 (mem_iUnion.mpr ⟨q.1, interior_subset (interior_of_hit hd hw hq i .rfl)⟩)
  have hc := sector_cell hn i
  have he := closure_minimal hs hcl
  rw [hc.body.convex.closure_interior_eq_closure_of_nonempty_interior hc.thick,
    hc.body.closed.closure_eq] at he
  exact he

private theorem apart_of_balanced [Finite ι] (hd : 2 ≤ d) (ha : Legal T A)
    (hb : Balanced d T A) {j j' : ι} (hne : j ≠ j') :
    Disjoint (interior (action (2*d) (A j) '' piece (2*d) T))
      (interior (action (2*d) (A j') '' piece (2*d) T)) := by
  have hn : 3 ≤ 2*d := by omega
  let C (t : ι) (l : Label) := action (2*d) (A t) '' (mark (2*d) l '' T.E l)
  have hcl (t l) : IsClosed (C t l) := ((mark_region hn T l).image _).closed
  rw [image_piece, image_piece]
  apply disjoint_interiors_iUnion (hcl j) (hcl j')
  intro l l'
  obtain ⟨i,hi⟩ := slot_exists hd (slot d (A j) l)
  obtain ⟨i',hi'⟩ := slot_exists hd (slot d (A j') l')
  have hp := interior_mono (mark_sub_sec hd ha j l i hi)
  have hp' := interior_mono (mark_sub_sec hd ha j' l' i' hi')
  by_cases he : i = i'
  · subst i'
    apply disjoint_left.mpr
    intro z hz hz'
    let U := interior (C j l) ∩ interior (C j' l')
    have ho : IsOpen U := isOpen_interior.inter isOpen_interior
    obtain ⟨p,hp₀⟩ := (secEquiv hn i).surjective z
    obtain ⟨w,hw,hw'⟩ := (clean_dense T A).exists_mem_open
      (ho.preimage (secEquiv hn i).continuous) ⟨p,by rw [mem_preimage,hp₀]; exact ⟨hz,hz'⟩⟩
    have hw₁ := interior_subset hw'.1
    have hw₂ := interior_subset hw'.2
    unfold C at hw₁ hw₂
    rw [image_mark hd _ _ _ _ hi, (secEquiv hn i).injective.mem_set_image] at hw₁
    rw [image_mark hd _ _ _ _ hi', (secEquiv hn i).injective.mem_set_image] at hw₂
    have hu := hb (i.val+1) w ((chart_interior hn i w).mp (hp hw'.1)) hw
    exact hne (congrArg Prod.fst (hu.unique (y₁ := (j,l)) (y₂ := (j',l'))
      ⟨hi,hw₁⟩ ⟨hi',hw₂⟩))
  · exact (sector_apart hn he).mono hp hp'

theorem tiles_of_balanced [Finite ι] (hd : 2 ≤ d) (ha : Legal T A)
    (hb : Balanced d T A) : Tiles d T A :=
  ⟨cover_of_balanced hd ha hb, fun _ _ hne => apart_of_balanced hd ha hb hne⟩

theorem tiles_iff [Finite ι] (hd : 2 ≤ d) (ha : Legal T A) :
    Tiles d T A ↔ Balanced d T A :=
  ⟨balanced_of_tiles hd ha, tiles_of_balanced hd ha⟩

theorem Tiles.splits [Fintype ι] (hd : 2 ≤ d) (ht : Tiles d T A) :
    Splits (2*d) (Fintype.card ι) := by
  have hn : 3 ≤ 2*d := by omega
  have h := piece_region hn T
  refine splits_of_tiling (fun j => action (2*d) (A j)) h ?_ ht rfl
  have hz := sec_origin_mem hn
  rw [← ht.cover] at hz
  obtain ⟨j,z,hz,-⟩ := mem_iUnion.mp hz
  obtain ⟨K,_,hk,he⟩ := h
  rw [he] at hz ⊢
  obtain ⟨C,hC,-⟩ := mem_sUnion.mp hz
  exact (hk C hC).thick.mono (interior_mono (subset_sUnion_of_mem hC))

end Poly.Lift
