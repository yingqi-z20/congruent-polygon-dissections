module

public import Poly.CommonCenter
public import Poly.CommonLocal

@[expose] public section

/-! Necessary conditions in the common-point classification. -/

noncomputable section
namespace Poly.Dissection
open Set Hepta Complex Common
open scoped ComplexConjugate
variable {n k : ℕ} (D : Dissection n k) {x d : ℂ}

theorem common_dvd (hn : 3 ≤ n) (h : ∀ i, D.f i x = d) : k ∣ 2 * n := by
  obtain ⟨y, hy⟩ := D.common_origin hn h
  exact D.center_dvd (by omega) hy

/-- With a common image off the centre, distinct placements can differ
only by reflection in the line joining that point to the centre. -/
theorem common_axis (hn : 3 ≤ n) (hd : d ≠ 0) (h : ∀ i, D.f i x = d)
    {i j : Fin k} (hne : i ≠ j) : D.rel i j = axis d hd := by
  obtain ⟨y, hy⟩ := D.common_origin hn h
  exact (fixed_center hd (D.rel_fixes h i j) (D.rel_fixes hy i j)).resolve_left
    (D.rel_ne_refl hne)

/-- The reflection in question is a symmetry of the mother polygon.
Its multiplier records exactly which axis is allowed. -/
theorem common_reflection (hn : 3 ≤ n) (hd : d ≠ 0) (h : ∀ i, D.f i x = d)
    {i j : Fin k} (hne : i ≠ j) :
    D.rel i j = axis d hd ∧ axis d hd '' frame n 1 = frame n 1 ∧
      (d / conj d)^n = 1 := by
  have hn' : 0 < n := by omega
  have h1 : (1 : ℂ) ∈ crown n 1 := rfl
  obtain ⟨o, ho⟩ := D.covered (subset_convexHull ℝ _ h1)
  obtain ⟨l, hl⟩ : ∃ l, o ≠ l := by
    by_cases he : o = i
    · exact ⟨j, he ▸ hne⟩
    · exact ⟨i, he⟩
  have hm := D.sub l (D.rel_mem o l ho)
  rw [D.common_axis hn hd h hl] at hm
  have hu : ‖axis d hd 1‖ = 1 := by
    rw [← dist_zero_right, ← axis_zero hd, IsometryEquiv.dist_eq, dist_zero_right, norm_one]
  have hc := unit_crown hn' hm hu
  exact ⟨D.common_axis hn hd h hne, crown_motion hn' _ (axis_zero hd) h1 hc,
    by simpa [axis_apply, crown] using hc⟩

theorem common_at_most_two (hn : 3 ≤ n) (hd : d ≠ 0) (h : ∀ i, D.f i x = d) :
    k ≤ 2 := by
  by_contra! hk
  let i : Fin k := ⟨0, by omega⟩
  let j : Fin k := ⟨1, by omega⟩
  let l : Fin k := ⟨2, by omega⟩
  have hij : i ≠ j := by simp [i, j]
  have hil : i ≠ l := by simp [i, l]
  have hjl : j ≠ l := by simp [j, l]
  exact hjl (D.rel_injective i ((D.common_axis hn hd h hij).trans
    (D.common_axis hn hd h hil).symm))

/-- The full obstruction for at least three pieces. The common point need
not lie in the prototype and its image need not lie in the polygon. -/
theorem common_center (hn : 3 ≤ n) (hk : 3 ≤ k) (h : ∀ i, D.f i x = d) :
    d = 0 ∧ k ∣ 2 * n := by
  refine ⟨?_, D.common_dvd hn h⟩
  by_contra hd
  have := D.common_at_most_two hn hd h
  omega

end Poly.Dissection
