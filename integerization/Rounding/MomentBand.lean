module

public import Rounding.Transit
public import Rounding.AverageBand

@[expose] public section

/-! A localized balanced summand has zero displacement on a box containing
its entire support. If its displacement on a box is nonzero, the centre
must lie in the boundary band of every edge in the support. -/

noncomputable section
namespace Rounding.Graph
open scoped Classical

variable {V E : Type} {G : Graph V E} {d B r R : ℕ} {M : ℝ}
    {s : Finset E} {π : V → Grid d} {z : E → ℝ}

/-- The balance identity with a coordinate potential. -/
theorem Bal.moment_zero (h : G.Bal s z)
    {x : Grid d} (hin : ∀ e ∈ s, z e ≠ 0 → π (G.src e) ∈ box x r) (j : Fin d) :
    G.moment s π r z x j = 0 := by
  refine Eq.trans ?_ (h (fun v => (π v j : ℝ)))
  apply Finset.sum_congr rfl
  intro e he
  by_cases hz : z e = 0
  · simp [hz]
  exact ite_eq_left (hin e he hz)

/-- A contributing summand is visible from the band of each of its edges. -/
theorem Bal.moment_band (h : G.Bal s z)
    (hne : ∀ e ∈ s, ∀ f ∈ s, z e ≠ 0 → z f ≠ 0 → π (G.src f) ∈ box (π (G.src e)) R)
    (hR : R ≤ r) {x : Grid d} {j : Fin d} (hm : G.moment s π r z x j ≠ 0)
    (e : E) (he : e ∈ s) (hz : z e ≠ 0) :
    x ∈ box (π (G.src e)) (r+R) \ box (π (G.src e)) (r-R) := by
  apply Finset.mem_sdiff.mpr
  constructor
  · by_contra hout
    apply hm
    apply Finset.sum_eq_zero
    intro f hf
    by_cases hf' : z f = 0
    · simp [hf']
    apply ite_eq_right
    intro hi
    apply hout
    rw [mem_box]
    intro k
    have h₁ := mem_box.mp hi k
    have h₂ := mem_box.mp (hne e he f hf hz hf') k
    simp only [abs_le] at h₁ h₂ ⊢
    omega
  · intro hi
    apply hm
    apply h.moment_zero
    intro f hf hf'
    rw [mem_box]
    intro k
    have h₁ := mem_box.mp hi k
    have h₂ := mem_box.mp (hne e he f hf hz hf') k
    simp only [abs_le] at h₁ h₂ ⊢
    omega

theorem Bal.moment_local (h : G.Bal s z)
    (hne : ∀ e ∈ s, ∀ f ∈ s, z e ≠ 0 → z f ≠ 0 → π (G.src f) ∈ box (π (G.src e)) R)
    (hB : ∀ e ∈ s, π (G.dst e) ∈ box (π (G.src e)) B)
    (hR : R ≤ r) (x : Grid d) (j : Fin d) :
    |G.moment s π r z x j| ≤ ∑ e ∈ s,
      if x ∈ box (π (G.src e)) (r+R) \ box (π (G.src e)) (r-R) then |z e| * B else 0 := by
  by_cases hm : G.moment s π r z x j = 0
  · rw [hm,abs_zero]
    apply Finset.sum_nonneg
    intro e _
    split <;> positivity
  unfold moment
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro e he
  by_cases hz : z e = 0
  · simp [hz]
  rw [ite_eq_left (h.moment_band hne hR hm e he hz)]
  split
  · rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast mem_box.mp (hB e he) j) (abs_nonneg _)
  · rw [abs_zero]
    positivity

private theorem moment_sum {n : ℕ} (a : Fin n → E → ℝ)
    (hz : ∀ e ∈ s, ∑ i, a i e = z e) (x : Grid d) (j : Fin d) :
    G.moment s π r z x j = ∑ i, G.moment s π r (a i) x j := by
  unfold moment
  rw [Finset.sum_comm (s := Finset.univ)]
  apply Finset.sum_congr rfl
  intro e he
  rw [Finset.sum_ite_irrel,← Finset.sum_mul,hz e he,Finset.sum_const_zero]

/-- Congestion gives a pointwise estimate independent of the number
of localized summands. -/
theorem Packed.moment_local (h : G.Packed s π R M z)
    (hB : ∀ e ∈ s, π (G.dst e) ∈ box (π (G.src e)) B)
    (hR : R ≤ r) (x : Grid d) (j : Fin d) :
    |G.moment s π r z x j| ≤ ∑ e ∈ s,
      if x ∈ box (π (G.src e)) (r+R) \ box (π (G.src e)) (r-R) then M * B else 0 := by
  obtain ⟨n,a,hbal,hnear,hz,hM⟩ := h
  rw [moment_sum a hz]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply (Finset.sum_le_sum (fun i _ => (hbal i).moment_local (hnear i) hB hR x j)).trans
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro e he
  rw [Finset.sum_ite_irrel,← Finset.sum_mul,Finset.sum_const_zero]
  split
  · exact mul_le_mul_of_nonneg_right (hM e he) (Nat.cast_nonneg _)
  · exact le_rfl

end Rounding.Graph
