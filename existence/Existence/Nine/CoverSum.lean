module

public import Existence.Nine.Fan

/-! The two record sums evaluated as chamber multiplicities, with the
target sum reindexed by the actual edge labels in each rotated chamber. -/

@[expose] public section
noncomputable section
namespace Existence.Nine
open Table

private def indexEquiv : H ≃ Fin 18 :=
  Equiv.ofBijective (fun i => ⟨idx i, idx_lt i⟩) (by
    constructor
    · exact fun i j h => idx_injective (congrArg Fin.val h)
    · intro l
      obtain ⟨i,hi⟩ := idx_surj l l.isLt
      exact ⟨i,Fin.ext hi⟩)

private theorem sum_index (f : ℕ → ℤ) :
    ∑ l ∈ Finset.range 18, f l = ∑ i : H, f (idx i) := by
  rw [← Fin.sum_univ_eq_sum_range f]
  exact (Fintype.sum_equiv indexEquiv _ _ (fun _ => rfl)).symm

private theorem edges_zero {x : ℕ} (hs : shapeOK x = true)
    {S T : Set ℂ} (hm : ∀ z ∈ D, mass x z = ind S z)
    (hw : ∀ z ∈ D, (∑ h : H, ind S (gf h⁻¹ z)) = ind T z)
    (y : ℂ) (hy : y ∈ D) : edges x Z6.zero y = ind T y := by
  rw [edges_mass hs _ hy, ← hw y hy]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [Z6.eval_zero, zero_div, sub_zero]
  exact hm _ ((gf_D h⁻¹ y).mpr hy)

private theorem cell_shape {x w : ℕ} (hc : cellOK 24576 x w = true) :
    shapeOK x = true := by
  simp only [cellOK, Bool.and_eq_true] at hc
  exact hc.1.1.1.1

theorem source_sum {V W : ℕ → ℕ}
    (hc : ∀ c < 10522, cellOK 24576 (V c) (W c) = true)
    (hs : shapeOK (V 10523) = true)
    (hm : ∀ x ∈ D, mass (V 10523) x = ind Wt x)
    (hw : ∀ x ∈ D, (∑ h : H, ind Wt (gf h⁻¹ x)) = ind P x)
    (hr : ∀ y : ℂ, (∑ c ∈ Finset.range 10522, edges (V c) Z6.zero y) = edges (V 10523) Z6.zero y)
    (y : ℂ) (hy : y ∈ D) :
    (∑ c ∈ Finset.range 10522, ∑ h : H, mass (V c) (gf h⁻¹ y)) = ind P y := by
  rw [← edges_zero hs hm hw y hy, ← hr]
  refine Finset.sum_congr rfl fun c h => ?_
  rw [edges_mass (cell_shape (hc c (Finset.mem_range.mp h))) _ hy]
  simp only [Z6.eval_zero,zero_div,sub_zero]

private theorem reindex (x w : ℕ) (hs : shapeOK x = true) (y : ℂ) (hy : y ∈ D) :
    (∑ l ∈ Finset.range 18, (wA w l : ℤ) * edges x (labelV l) y) =
    ∑ i : H, ∑ h : H, (wA w (idx (h⁻¹ * i)) : ℤ) * mass x (gf h⁻¹ (y - gf i vv)) := by
  rw [sum_index]
  simp only [edges_mass hs _ hy, label_eval, Finset.mul_sum]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun h _ => ?_
  symm
  refine Fintype.sum_equiv (Equiv.mulLeft h⁻¹) _ _ fun i => ?_
  rw [gf_sub, ← gf_mul]; rfl

theorem target_sum {V W : ℕ → ℕ}
    (hc : ∀ c < 10522, cellOK 24576 (V c) (W c) = true)
    (hs : shapeOK (V 10522) = true)
    (hm : ∀ x ∈ D, mass (V 10522) x = ind Y0 x)
    (hw : ∀ x ∈ D, (∑ h : H, ind Y0 (gf h⁻¹ x)) = ind Y x)
    (hr : ∀ y : ℂ, (∑ c ∈ Finset.range 10522, ∑ l ∈ Finset.range 18,
      (wA (W c) l : ℤ) * edges (V c) (labelV l) y) = 24576 * edges (V 10522) Z6.zero y)
    (y : ℂ) (hy : y ∈ D) :
    (∑ c ∈ Finset.range 10522, ∑ i : H, ∑ h : H,
      (wA (W c) (idx (h⁻¹ * i)) : ℤ) * mass (V c) (gf h⁻¹ (y - gf i vv))) = 24576 * ind Y y := by
  rw [← edges_zero hs hm hw y hy, ← hr]
  exact Finset.sum_congr rfl fun c h =>
    (reindex (V c) (W c) (cell_shape (hc c (Finset.mem_range.mp h))) y hy).symm

end Existence.Nine
