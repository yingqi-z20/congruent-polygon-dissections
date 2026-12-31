module

public import Poly.OrbitGroupsCorner

@[expose] public section

/-! Group the actual copies by the symmetries of the outer polygon.
The bounds also apply to any refinement into nonempty groups. -/

noncomputable section
namespace Poly.OrbitGroups
open Set Hepta Common

variable {n k r : ℕ} {D : Dissection n k}

def Same (D : Dissection n k) (i j : Fin k) : Prop :=
  ∃ g : Iso, g '' frame n 1 = frame n 1 ∧ g '' D.part i = D.part j

theorem inverse_image {A B : Set ℂ} {g : Iso} (h : g '' A = B) : g.symm '' B = A :=
  h ▸ g.toEquiv.symm_image_image A

def relation (D : Dissection n k) : Setoid (Fin k) where
  r := Same D
  iseqv := by
    constructor
    · intro i
      exact ⟨IsometryEquiv.refl ℂ,image_id _,image_id _⟩
    · rintro i j ⟨g,hg,h⟩
      exact ⟨g.symm,inverse_image hg,inverse_image h⟩
    · rintro i j l ⟨g,hg,h⟩ ⟨f,hf,e⟩
      exact ⟨g.trans f,(image_image f g _).symm.trans (by rw [hg,hf]),
        (image_image f g _).symm.trans (by rw [h,e])⟩

/-- Number of equivalence classes under all outer-frame symmetries. -/
def count (D : Dissection n k) : ℕ := Nat.card (Quotient (relation D))

structure Grouping (D : Dissection n k) (r : ℕ) where
  label : Fin k → Fin r
  onto : Function.Surjective label
  same : ∀ {i j}, label i = label j → Same D i j

def canonical (D : Dissection n k) : Grouping D (count D) where
  label := (Finite.equivFin _).toFun ∘ Quotient.mk (relation D)
  onto := (Finite.equivFin _).surjective.comp Quotient.mk_surjective
  same := fun h => Quotient.exact ((Finite.equivFin _).injective h)

theorem canonical_eq (D : Dissection n k) (i j : Fin k) :
    (canonical D).label i = (canonical D).label j ↔ Same D i j :=
  ⟨(canonical D).same,fun h => congrArg (Finite.equivFin (Quotient (relation D))) (Quotient.sound h)⟩

theorem part_injective (D : Dissection n k) : Function.Injective D.part := by
  intro i j he
  obtain ⟨z,hz⟩ := D.part_thick i
  by_contra hne
  have hj : z ∈ interior (D.part j) := he ▸ hz
  exact disjoint_left.mp (D.apart hne) hz hj

theorem part_regular (D : Dissection n k) (i) : closure (interior (D.part i)) = D.part i := by
  apply Subset.antisymm (closure_minimal interior_subset (D.region i).closed)
  obtain ⟨K,_,hc,he⟩ := D.region i
  intro z hz
  obtain ⟨C,hC,hz⟩ := mem_sUnion.mp (he ▸ hz : z ∈ ⋃₀ K)
  have hb := (hc C hC).body
  have hs : C ⊆ D.part i := by rw [he]; exact subset_sUnion_of_mem hC
  apply closure_mono (interior_mono hs)
  rw [hb.convex.closure_interior_eq_closure_of_nonempty_interior hb.thick]
  exact subset_closure hz

theorem part_unique {i j : Fin k} {z : ℂ} (hi : z ∈ interior (D.part i)) (hj : z ∈ D.part j) :
    i = j := by
  rw [← part_regular D j] at hj
  obtain ⟨w,hw,hj'⟩ := mem_closure_iff.mp hj _ isOpen_interior hi
  exact by_contra fun hne => disjoint_left.mp (D.apart hne) hw hj'

namespace Grouping

variable (A : Grouping D r)

def size (i : Fin r) := Fintype.card {j // A.label j = i}

def rep (i : Fin r) : Fin k := (A.onto i).choose

theorem label_rep (i : Fin r) : A.label (A.rep i) = i := (A.onto i).choose_spec

theorem size_pos (i) : 0 < A.size i :=
  Fintype.card_pos_iff.mpr ⟨⟨_,A.label_rep i⟩⟩

theorem size_sum : ∑ i, A.size i = k := by
  simpa [size] using Fintype.sum_fiberwise A.label (fun _ => (1:ℕ))

theorem size_one {a : Fin r} (ha : A.size a = 1) {i j : Fin k}
    (hi : A.label i = a) (hj : A.label j = a) : i = j := by
  obtain ⟨q,hq⟩ := Fintype.card_eq_one_iff.mp ha
  exact congrArg Subtype.val ((hq ⟨i,hi⟩).trans (hq ⟨j,hj⟩).symm)

/-- Give each copy in the group a distinct symmetry carrying a chosen
representative i to it. -/
private theorem slots (hn : 3 ≤ n) {t : Fin r} {i : Fin k} (hi : A.label i = t) :
    ∃ f : {j // A.label j = t} → Bool × Fin n, Function.Injective f ∧
      ∀ j, sym n (f j) '' D.part i = D.part j.val := by
  have get (j : {j // A.label j = t}) :
      ∃ a, sym n a '' D.part i = D.part j.val := by
    obtain ⟨g,hg,h⟩ := A.same (hi.trans j.property.symm)
    obtain ⟨a,rfl⟩ := sym_exists (by omega) g (center_fixed hn g hg) hg
    exact ⟨a,h⟩
  choose f hf using get
  refine ⟨f,?_,hf⟩
  intro j l he
  apply Subtype.ext
  apply part_injective D
  rw [← hf,← hf,he]

theorem size_le (hn : 3 ≤ n) (t : Fin r) : A.size t ≤ 2*n := by
  obtain ⟨f,hf,_⟩ := A.slots hn (A.label_rep t)
  simpa [size] using Fintype.card_le_of_injective f hf

private theorem full_slots (hn : 3 ≤ n) {i : Fin k} (hi : A.size (A.label i) = 2*n) :
    ∃ e : {j // A.label j = A.label i} ≃ Bool × Fin n,
      ∀ j, sym n (e j) '' D.part i = D.part j.val := by
  obtain ⟨f,hf,h⟩ := A.slots hn (rfl : A.label i = A.label i)
  exact ⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr
    ⟨hf,by simpa [size] using hi⟩),h⟩

theorem full_image (hn : 3 ≤ n) {i : Fin k} (hi : A.size (A.label i) = 2*n)
    {g : Iso} (hg : g '' frame n 1 = frame n 1) :
    ∃ j, A.label j = A.label i ∧ g '' D.part i = D.part j := by
  obtain ⟨e,he⟩ := A.full_slots hn hi
  obtain ⟨u,rfl⟩ := sym_exists (by omega) g (center_fixed hn g hg) hg
  obtain ⟨j,rfl⟩ := e.surjective u
  exact ⟨j.val,j.property,he j⟩

theorem full_asymm (hn : 3 ≤ n) {i : Fin k} (hi : A.size (A.label i) = 2*n) :
    starRingEnd ℂ '' D.part i ≠ D.part i := by
  intro hs
  obtain ⟨e,he⟩ := A.full_slots hn hi
  let u : Bool × Fin n := (false,⟨0,by omega⟩)
  let v : Bool × Fin n := (true,⟨0,by omega⟩)
  have hu : ⇑(sym n u) = id := by funext z; simp [u,sym_apply]
  have hv : ⇑(sym n v) = starRingEnd ℂ := by funext z; simp [v,sym_apply]
  have heq : e.symm u = e.symm v := by
    apply Subtype.ext
    apply part_injective D
    rw [← he,← he,e.apply_symm_apply,e.apply_symm_apply,hu,hv,image_id,hs]
  exact Bool.false_ne_true (congrArg Prod.fst (e.symm.injective heq))

/-- A singleton cannot be the entire remainder after taking an arbitrary
number of full groups. The remainder would be invariant, but a full group
cannot meet the real vertex and an invariant piece meeting it must fill
the whole placement orbit by itself. -/
theorem not_one_rest_full (hn : 3 ≤ n) (hk : 1 < k) {a : Fin r}
    (ha : A.size a = 1) (hfull : ∀ b, b ≠ a → A.size b = 2*n) : False := by
  let i := A.rep a
  have hi : A.label i = a := A.label_rep a
  have sub (g : Iso) (hg : g '' frame n 1 = frame n 1) : g '' D.part i ⊆ D.part i := by
    apply image_subset_iff.mpr
    refine (part_regular D i).symm.subset.trans ?_
    apply closure_minimal
    · intro z hz
      have hz' := mem_image_of_mem g (D.sub i (interior_subset hz))
      rw [hg] at hz'
      obtain ⟨j,hj⟩ := D.covered hz'
      by_cases he : A.label j = a
      · rwa [A.size_one ha he hi] at hj
      obtain ⟨l,hl,hl'⟩ := A.full_image hn (hfull _ he) (inverse_image hg)
      have hm := mem_image_of_mem g.symm hj
      rw [hl',IsometryEquiv.symm_apply_apply] at hm
      exact (he (hl.symm.trans ((congrArg A.label (part_unique hz hm).symm).trans hi))).elim
    · exact (D.region i).closed.preimage g.continuous
  have hstable : Stable n (D.part i) := by
    intro g hg
    exact Subset.antisymm (sub g hg) (fun z hz =>
      ⟨g.symm z,sub g.symm (inverse_image hg) (mem_image_of_mem g.symm hz),
        g.apply_symm_apply z⟩)
  obtain ⟨j,hj⟩ := D.covered (subset_convexHull ℝ _ (show (1:ℂ) ∈ crown n 1 from rfl))
  have hj' : A.label j = a := by
    by_contra hne
    have hs := hstable.corner hn (D.rel i j) (by rw [D.rel_part]; exact D.sub j)
      (by rwa [D.rel_part])
    rw [D.rel_part] at hs
    exact A.full_asymm hn (hfull _ hne) hs
  rw [A.size_one ha hj' hi] at hj
  let _ : Nontrivial (Fin k) :=
    Fintype.one_lt_card_iff_nontrivial.mp (by simpa using hk)
  obtain ⟨l,hl⟩ := exists_ne i
  have h := hstable.unique hn hj (D.rel i l) (by rw [D.rel_part]; exact D.sub l)
  rw [D.rel_part] at h
  exact hl (part_injective D h)

end Grouping
end Poly.OrbitGroups
