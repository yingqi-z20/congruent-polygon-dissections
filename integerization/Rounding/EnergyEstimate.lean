module

public import Rounding.EnergyMove

/-! Bound the variation of the energy along a legal directed cycle.
The two column bounds control respectively the sum and the maximum
of the absolute changes in the measurements. -/

@[expose] public section

noncomputable section
namespace Rounding.Graph
open scoped Classical

variable {V E I : Type} {G : Graph V E}

variable {s : Finset E} {q : Finset V} {h f lo hi F g₀ : E → ℝ} {x : V} {p : List E}
  {A : I → E → ℝ} {T : Finset I} {C J P : ℝ}

theorem energy_sub (s : Finset E) (A : I → E → ℝ) (T : Finset I) (z y : E → ℝ) :
    energy s A T (z-y) = energy s A T z -
      2 * (∑ e ∈ s, y e * cost s A T z e) + energy s A T y := by
  rw [← cost_sum]
  simp only [energy, H_sub, Finset.mul_sum, ← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem cost_bound (hA : ∀ e ∈ s, ∑ i ∈ T, |A i e| ≤ C)
    (hH : ∀ i ∈ T, |H s A i (F-f)| ≤ P) (hP : 0 ≤ P) (e : E) (he : e ∈ s) :
    |cost s A T (F-f) e| ≤ C * P := by
  apply (Finset.abs_sum_le_sum_abs ..).trans
  calc
    _ ≤ ∑ i ∈ T, |A i e| * P := Finset.sum_le_sum (fun i hi => by
      rw [abs_mul, mul_comm]
      exact mul_le_mul_of_nonneg_left (hH i hi) (abs_nonneg _))
    _ ≤ C * P := by
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (hA e he) hP

private theorem inner_weight (G : Graph V E) (q : Finset V)
    (hp : (G.orient h).Walk (s.filter fun e => h e ≠ 0) x x p)
    (hd : p.Nodup) :
    ∑ e ∈ s, (if G.inner q e then |move h p e| else 0) = (G.count q p : ℝ) := by
  have hsub : p.toFinset ⊆ s := fun _ he =>
    (Finset.mem_filter.mp (hp.mem (List.mem_toFinset.mp he))).1
  rw [← Finset.sum_subset hsub
    (f := fun e => if G.inner q e then |move h p e| else 0)
    (fun e _ he => by simp [move, List.mem_toFinset.not.mp he])]
  rw [List.sum_toFinset _ hd]
  have hmap : p.map (fun e => if G.inner q e then |move h p e| else 0) =
      p.map (fun e => if G.inner q e then (1:ℝ) else 0) := by
    apply List.map_congr_left
    intro e he
    simp [move,he]
  rw [hmap]
  clear hp hd hsub hmap
  induction p with
  | nil => simp
  | cons e p ih =>
    rw [List.map_cons, List.sum_cons, ih, count_cons, Nat.cast_add]
    split <;> simp


theorem move_energy (hA : ∀ e ∈ s, ∑ i ∈ T, |A i e| ≤ C)
    (ha : ∀ i ∈ T, ∀ e ∈ s, |A i e| ≤ J)
    (hz : ∀ e ∈ s, ¬G.inner q e → ∀ i ∈ T, A i e = 0) (hJ : 0 ≤ J)
    (hp : (G.orient h).Walk (s.filter fun e => h e ≠ 0) x x p)
    (hd : p.Nodup) :
    energy s A T (move h p) ≤ C * J * (G.count q p : ℝ)^2 := by
  let y := move h p
  have hw := inner_weight G q hp hd
  have hmax (i : I) (hi : i ∈ T) : |H s A i y| ≤ J * (G.count q p : ℝ) := by
    apply (Finset.abs_sum_le_sum_abs ..).trans
    rw [← hw, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro e he
    by_cases hin : G.inner q e
    · rw [ite_eq_left hin, abs_mul, mul_comm J]
      exact mul_le_mul_of_nonneg_left (ha i hi e he) (abs_nonneg _)
    · simp [hin, hz e he hin i hi]
  have hsum : ∑ i ∈ T, |H s A i y| ≤ C * (G.count q p : ℝ) := by
    apply (Finset.sum_le_sum (s := T)
      (fun i _ => Finset.abs_sum_le_sum_abs (fun e => y e * A i e) s)).trans
    rw [Finset.sum_comm, ← hw, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro e he
    by_cases hin : G.inner q e
    · simp only [abs_mul, ← Finset.mul_sum, ite_eq_left hin]
      rw [mul_comm C]
      exact mul_le_mul_of_nonneg_left (hA e he) (abs_nonneg _)
    · rw [ite_eq_right hin, mul_zero]
      exact (Finset.sum_eq_zero (fun i hi => by simp [hz e he hin i hi])).le
  calc
    _ ≤ ∑ i ∈ T, |H s A i y| * (J * (G.count q p : ℝ)) := by
      apply Finset.sum_le_sum
      intro i hi
      rw [← sq_abs, pow_two]
      exact mul_le_mul_of_nonneg_left (hmax i hi) (abs_nonneg _)
    _ ≤ C * (G.count q p : ℝ) * (J * G.count q p) := by
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right hsum (by positivity)
    _ = _ := by ring

theorem cycle_cost (hl : IsIntOn s lo) (hh : IsIntOn s hi)
    (hmin : G.Minimizes s f lo hi A T F)
    (hg : ∀ e ∈ s, lo e ≤ g₀ e ∧ g₀ e ≤ hi e)
    (hA : ∀ e ∈ s, ∑ i ∈ T, |A i e| ≤ C)
    (ha : ∀ i ∈ T, ∀ e ∈ s, |A i e| ≤ J)
    (hz : ∀ e ∈ s, ¬G.inner q e → ∀ i ∈ T, A i e = 0) (hJ : 0 ≤ J)
    (hp : (G.orient (F-g₀)).Walk (s.filter fun e => (F-g₀) e ≠ 0) x x p)
    (hd : p.Nodup) :
    toll (fun e => direction (F-g₀) e * cost s A T (F-f) e) p ≤
      (C * J / 2) * (G.count q p : ℝ)^2 := by
  have hmove := move_legal hl hh hmin.legal hg hp hd
  have hopt := hmin.minimal _ hmove
  rw [sub_right_comm F, energy_sub _ _ _ (F-f), move_sum hp hd] at hopt
  linarith [move_energy hA ha hz hJ hp hd]

end Rounding.Graph
