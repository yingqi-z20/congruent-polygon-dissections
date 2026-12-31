module

public import Rounding.MeasureBasic

/-! Column and row bounds for translated displacement measurements. -/

@[expose] public section
noncomputable section
namespace Rounding.Graph
open scoped Classical


variable {V E : Type} {d : ℕ} (G : Graph V E)

theorem fullMeasure_abs (π : V → Grid d) (r B : ℕ) (e : E)
    (he : π (G.dst e) ∈ box (π (G.src e)) B) (i : Grid d × Fin d) :
    |G.fullMeasure π r i e| ≤ (B : ℝ) := by
  unfold fullMeasure
  split
  · exact_mod_cast (mem_box.mp he i.2)
  · simp

theorem measure_abs (q : Finset V) (π : V → Grid d) (r B : ℕ) (e : E)
    (he : π (G.dst e) ∈ box (π (G.src e)) B) (i : Grid d × Fin d) :
    |G.measure q π r i e| ≤ (B : ℝ) := by
  unfold measure
  split
  · exact G.fullMeasure_abs π r B e he i
  · simp

theorem fullMeasure_sum_abs (π : V → Grid d) (T : Finset (Grid d × Fin d)) (r B : ℕ) (e : E)
    (he : π (G.dst e) ∈ box (π (G.src e)) B) :
    ∑ i ∈ T, |G.fullMeasure π r i e| ≤ (vol d r : ℝ) * d * B := by
  let U := (box (π (G.src e)) r) ×ˢ (Finset.univ : Finset (Fin d))
  have hz (i : Grid d × Fin d) (hi : i ∉ U) : G.fullMeasure π r i e = 0 := by
    unfold fullMeasure
    split
    · rename_i h
      exfalso
      apply hi
      refine Finset.mem_product.mpr ⟨mem_box.mpr ?_, Finset.mem_univ _⟩
      intro j
      rw [abs_sub_comm]
      exact mem_box.mp h j
    · rfl
  have hs : T ∩ U ⊆ T := Finset.inter_subset_left
  rw [← Finset.sum_subset hs (fun i _ hi => by
    rw [hz i (fun h => hi (Finset.mem_inter.mpr ⟨by assumption,h⟩)), abs_zero])]
  apply (Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
    (fun _ _ _ => abs_nonneg _)).trans
  have h := U.sum_le_card_nsmul (fun i => |G.fullMeasure π r i e|) B
    (fun i _ => G.fullMeasure_abs π r B e he i)
  simpa [U,vol,nsmul_eq_mul] using h

theorem measure_sum_abs (q : Finset V) (π : V → Grid d)
    (T : Finset (Grid d × Fin d)) (r B : ℕ) (e : E)
    (he : π (G.dst e) ∈ box (π (G.src e)) B) :
    ∑ i ∈ T, |G.measure q π r i e| ≤ (vol d r : ℝ) * d * B := by
  by_cases h : G.inner q e
  · simpa only [measure, ite_eq_left h] using G.fullMeasure_sum_abs π T r B e he
  · simp [measure, h]
    positivity

theorem sum_abs_H {I : Type} {s : Finset E} {A : I → E → ℝ} {T : Finset I}
    {z : E → ℝ} {C M : ℝ} (hM : 0 ≤ M)
    (hz : ∀ e ∈ s, |z e| ≤ M) (hA : ∀ e ∈ s, ∑ i ∈ T, |A i e| ≤ C) :
    ∑ i ∈ T, |H s A i z| ≤ (s.card : ℝ) * (M * C) := by
  apply (Finset.sum_le_sum (s := T)
    (fun i _ => Finset.abs_sum_le_sum_abs (fun e => z e * A i e) s)).trans
  rw [Finset.sum_comm, ← nsmul_eq_mul]
  apply Finset.sum_le_card_nsmul
  intro e he
  simp only [abs_mul, ← Finset.mul_sum]
  exact mul_le_mul (hz e he) (hA e he)
    (Finset.sum_nonneg (fun _ _ => abs_nonneg _)) hM

end Rounding.Graph
