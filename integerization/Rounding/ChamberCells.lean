module

public import Rounding.ChamberHull

@[expose] public section

/-! A truth pattern for finitely many affine comparisons defines a chamber.
A comparison that vanishes identically imposes no constraint and always
has the same truth value. The strict chamber is open in the entire plane. -/

noncomputable section
namespace Rounding.Chamber
open scoped Classical
open Set

variable {I : Type} {D S : Set ℂ}

def pattern (L : I → (ℂ →ᵃ[ℝ] ℝ)) (x : ℂ) : Set I := {i | 0 < L i x}

def signed (L : I → (ℂ →ᵃ[ℝ] ℝ)) (U : Set I) (i : I) : ℂ →ᵃ[ℝ] ℝ :=
  if L i = 0 then AffineMap.const ℝ ℂ (1 : ℝ) else if i ∈ U then L i else -L i

theorem strict_pattern (L : I → (ℂ →ᵃ[ℝ] ℝ)) {x : ℂ}
    (hx : ∀ i, L i ≠ 0 → L i x ≠ 0) :
    x ∈ strict (signed L (pattern L x)) := by
  intro i
  by_cases h : L i = 0
  · rw [signed, ite_eq_left h]
    exact zero_lt_one
  rw [signed, ite_eq_right h]
  by_cases hi : i ∈ pattern L x
  · rw [ite_eq_left hi]
    exact hi
  rw [ite_eq_right hi]
  exact neg_pos.mpr (lt_of_le_of_ne (le_of_not_gt hi) (hx _ h))

theorem same_pattern (L : I → (ℂ →ᵃ[ℝ] ℝ)) {x y : ℂ}
    (hy : ∀ i, L i ≠ 0 → L i y ≠ 0)
    (hw : y ∈ weak (signed L (pattern L x))) (i : I) :
    0 < L i x ↔ 0 < L i y := by
  by_cases h : L i = 0
  · rw [h]
    exact Iff.rfl
  have hi := hw i
  rw [signed, ite_eq_right h] at hi
  by_cases hp : i ∈ pattern L x
  · rw [ite_eq_left hp] at hi
    exact iff_of_true hp (lt_of_le_of_ne hi (hy i h).symm)
  rw [ite_eq_right hp] at hi
  exact iff_of_false hp (not_lt.mpr (neg_nonneg.mp hi))

variable [Finite I]

/-- The closed selection is a finite union of full-dimensional convex polygons,
and it agrees exactly with the selection on the dense test domain. -/
theorem polygons (L : I → (ℂ →ᵃ[ℝ] ℝ)) (hd : Dense D)
    (hreg : ∀ x ∈ D, ∀ i, L i ≠ 0 → L i x ≠ 0)
    (hs : S ⊆ D) (hb : Bornology.IsBounded S)
    (ht : ∀ x ∈ D, ∀ y ∈ D, (∀ i, 0 < L i x ↔ 0 < L i y) → (x ∈ S ↔ y ∈ S)) :
    (∃ K : Set (Set ℂ), K.Finite ∧
      (∀ C ∈ K, (∃ V : Set ℂ, V.Finite ∧ C = convexHull ℝ V) ∧ (interior C).Nonempty) ∧
      closure S = ⋃₀ K) ∧ closure S ∩ D = S ∧
        (S.Nonempty → (interior (closure S)).Nonempty) := by
  let cell (U : Set I) := weak (signed L U)
  let K := cell '' (pattern L '' S)
  have hfin : K.Finite := (pattern L '' S).toFinite.image cell
  have hstrict (x : ℂ) (hx : x ∈ S) : x ∈ strict (signed L (pattern L x)) :=
    strict_pattern L (hreg x (hs hx))
  have hinside (x : ℂ) (hx : x ∈ S) : x ∈ interior (cell (pattern L x)) :=
    interior_maximal (strict_subset _) (isOpen_strict _) (hstrict x hx)
  have hagree (x : ℂ) (hx : x ∈ S) (y : ℂ) (hy : y ∈ D)
      (hw : y ∈ cell (pattern L x)) : y ∈ S :=
    (ht x (hs hx) y hy (same_pattern L (hreg y hy) hw)).mp hx
  have hsub (x : ℂ) (hx : x ∈ S) : cell (pattern L x) ⊆ closure S := by
    unfold cell
    rw [← closure_strict _ ⟨x, hstrict x hx⟩]
    refine closure_minimal ?_ isClosed_closure
    intro y hy
    have hi : strict (signed L (pattern L x)) ∩ D ⊆ S :=
      fun z hz => hagree x hx z hz.2 (strict_subset _ hz.1)
    exact closure_mono hi ((isOpen_strict _).inter_closure ⟨hy, hd y⟩)
  have hUnion : closure S = ⋃₀ K := by
    apply Set.Subset.antisymm
    · apply closure_minimal
      · intro x hx
        exact ⟨_, ⟨_, ⟨x, hx, rfl⟩, rfl⟩, interior_subset (hinside x hx)⟩
      · apply hfin.isClosed_sUnion
        rintro _ ⟨U, _, rfl⟩
        exact isClosed_weak _
    · rintro y ⟨_, ⟨_, ⟨x, hx, rfl⟩, rfl⟩, hy⟩
      exact hsub x hx hy
  refine ⟨⟨K, hfin, ?_, hUnion⟩, ?_, ?_⟩
  · rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨hull _ (hb.closure.subset (hsub x hx)), x, hinside x hx⟩
  · rw [hUnion]
    apply Set.Subset.antisymm
    · rintro y ⟨⟨_, ⟨_, ⟨x, hx, rfl⟩, rfl⟩, hw⟩, hy⟩
      exact hagree x hx y hy hw
    · rw [← hUnion]
      exact fun _ hx => ⟨subset_closure hx, hs hx⟩
  · rintro ⟨x, hx⟩
    exact ⟨x, interior_mono (hsub x hx) (hinside x hx)⟩

end Rounding.Chamber
