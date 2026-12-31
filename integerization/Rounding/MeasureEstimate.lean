module

public import Rounding.MeasureBounds
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! The sum of squared changes is bounded by the circulation cost plus
the error on the comparison flow. A translated sample sum is controlled
by this energy, including samples outside the finite test set. -/

@[expose] public section
noncomputable section
namespace Rounding.Graph
open scoped Classical


variable {V E I : Type} {s : Finset E} {A : I → E → ℝ} {T : Finset I}
  {f F g₀ z : E → ℝ} {P K L : ℝ}

theorem energy_of_error (hP : 0 ≤ P)
    (hH : ∀ i ∈ T, |H s A i (F-f)| ≤ P)
    (hcost : ∑ i ∈ T, H s A i (F-f) * H s A i (F-g₀) ≤ K)
    (herr : ∑ i ∈ T, |H s A i (g₀-f)| ≤ L) :
    energy s A T (F-f) ≤ K + P * L := by
  have hi (i : I) : (H s A i (F-f))^2 =
      H s A i (F-f) * H s A i (F-g₀) + H s A i (F-f) * H s A i (g₀-f) := by
    simp only [H_sub]
    ring
  simp only [energy,hi,Finset.sum_add_distrib]
  apply add_le_add hcost
  apply le_trans _ (mul_le_mul_of_nonneg_left herr hP)
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i ht
  apply (le_abs_self _).trans
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (hH i ht) (abs_nonneg _)

theorem sum_sq_le_energy {α : Type} (U : Finset α) (j : α → I)
    (hinj : Set.InjOn j U) (hout : ∀ i ∉ T, H s A i z = 0) :
    |∑ u ∈ U, H s A (j u) z|^2 ≤ (U.card : ℝ) * energy s A T z := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq U
    (fun _ => (1:ℝ)) (fun u => H s A (j u) z)
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
  rw [sq_abs]
  apply hcs.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [← Finset.sum_image (f := fun i => (H s A i z)^2) hinj]
  have sub : U.image j ∩ T ⊆ U.image j := Finset.inter_subset_left
  rw [← Finset.sum_subset sub (fun i hi h => by
    rw [hout i (fun ht => h (Finset.mem_inter.mpr ⟨hi,ht⟩))]; simp)]
  exact Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
    (fun _ _ _ => sq_nonneg _)

theorem abs_H (i : I) (hP : 0 ≤ P) (hz : ∀ e ∈ s, |z e| ≤ P)
    (ha : ∀ e ∈ s, |A i e| ≤ K) :
    |H s A i z| ≤ (s.card : ℝ) * P * K := by
  rw [mul_assoc, ← nsmul_eq_mul]
  apply (Finset.abs_sum_le_sum_abs ..).trans
  apply Finset.sum_le_card_nsmul
  intro e he
  rw [abs_mul]
  exact mul_le_mul (hz e he) (ha e he) (abs_nonneg _) hP


variable {d : ℕ} (G : Graph V E) {π : V → Grid d} {B N : ℕ}

theorem measure_H (q : Finset V) (r : ℕ)
    (hB : ∀ e ∈ s, π (G.dst e) ∈ box (π (G.src e)) B)
    (hf : ∀ x : Grid d, (s.filter (fun e => π (G.src e) = x)).card ≤ B^2)
    (hz : ∀ e ∈ s, |z e| ≤ 2*(B : ℝ)) (i : Grid d × Fin d) :
    |H s (G.measure q π r) i z| ≤ (vol d r : ℝ) * (B : ℝ)^2 * (2*B) * B := by
  let U := box i.1 r
  let t := s.filter (fun e => π (G.src e) ∈ U)
  have sub : t ⊆ s := Finset.filter_subset _ _
  have maps : Set.MapsTo (fun e => π (G.src e)) (↑t) (↑U) :=
    fun _ he => (Finset.mem_filter.mp he).2
  have hcard : t.card ≤ vol d r * B^2 := by
    rw [Finset.card_eq_sum_card_fiberwise maps]
    have h := U.sum_le_card_nsmul
      (fun x => (t.filter (fun e => π (G.src e) = x)).card) (B^2)
      (fun x _ => (Finset.card_le_card (Finset.filter_subset_filter _ sub)).trans (hf x))
    simpa [U,vol] using h
  have ht : H s (G.measure q π r) i z = H t (G.measure q π r) i z := by
    symm
    apply Finset.sum_subset sub
    intro e he hn
    have he' : π (G.src e) ∉ box i.1 r := fun h => hn (Finset.mem_filter.mpr ⟨he,h⟩)
    simp [measure, fullMeasure, he']
  rw [ht]
  apply (abs_H i (by positivity : 0 ≤ 2 * (B : ℝ))
    (fun e he => hz e (sub he))
    (fun e he => G.measure_abs q π r B e (hB e (sub he)) i)).trans
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact_mod_cast hcard

theorem measure_outside (q : Finset V) (r : ℕ) (z : E → ℝ)
    (hsrc : ∀ e ∈ s, π (G.src e) ∈ box (0 : Grid d) N)
    (i : Grid d × Fin d) (hi : i ∉ tests d N r) :
    H s (G.measure q π r) i z = 0 := by
  apply Finset.sum_eq_zero
  intro e he
  have h : π (G.src e) ∉ box i.1 r := by
    intro h
    apply hi
    refine Finset.mem_product.mpr ⟨mem_box.mpr ?_, Finset.mem_univ _⟩
    intro j
    have h1 := abs_le.mp (mem_box.mp (hsrc e he) j)
    have h2 := abs_le.mp (mem_box.mp h j)
    rw [abs_le]
    omega
  simp [measure,fullMeasure,h]

end Rounding.Graph
