module

public import Poly.SectorParameterArea

@[expose] public section

/-! Section 5.1 of even6/sector: after a simultaneous possible exchange
of the two classes, the smaller area gives α. Each coefficient column
sums to k over the d opposite sector pairs, so the lines cannot all agree
when k/d is not integral. -/

noncomputable section
namespace Poly.Lift.Restrict

variable {d k : ℕ} {T : Template} {A : Fin k → Move}

private theorem nonintegral (h₀ : 2*d < k) (h₁ : k < 2*(2*d)) (h₂ : 2*k ≠ 3*(2*d)) :
    ¬d ∣ k := by
  rintro ⟨r,rfl⟩
  have h : 2 < r := Nat.lt_of_mul_lt_mul_left (by rwa [mul_comm d])
  have h' : r < 4 := Nat.lt_of_mul_lt_mul_left (show d*r < d*4 by omega)
  rw [show r = 3 by omega] at h₂
  omega

private theorem ratios (hd : 2 ≤ d) (h₀ : 2*d < k) (h₁ : k < 2*(2*d))
    (h₂ : 2*k ≠ 3*(2*d)) (h₃ : 3*k ≠ 5*(2*d)) :
    let r := k / (2*(d:ℝ))
    1 < r ∧ r < 2 ∧ 2*r ≠ 3 ∧ 3*r ≠ 5 := by
  have h : (0:ℝ) < 2*d := by exact_mod_cast (show 0 < 2*d by omega)
  dsimp only
  rw [lt_div_iff₀ h,one_mul,div_lt_iff₀ h,← mul_div_assoc,← mul_div_assoc,
    ne_eq,div_eq_iff h.ne',ne_eq,div_eq_iff h.ne']
  exact ⟨by exact_mod_cast h₀,by exact_mod_cast h₁,by exact_mod_cast h₂,by exact_mod_cast h₃⟩

private theorem nonnegative (d : ℕ) (T : Template) (b : Bool) : 0 ≤ classArea d T b :=
  add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg

private theorem normal {o : Bool} {u v C : ℝ} (hd : 2 ≤ d)
    (hu : 0 ≤ u) (huv : u ≤ v) (hc : 0 < C)
    (h : ∀ j, coeff d A o j false * u + coeff d A o j true * v = C) :
    0 ≤ u/(u+v) ∧ u/(u+v) ≤ 1/2 ∧ ∀ j, areaEq (k / (2*(d:ℝ))) (u/(u+v))
      (coeff d A o j false,coeff d A o j true) := by
  have he := Finset.sum_congr (rfl : Finset.range d = _) fun j _ => h j
  rw [Finset.sum_add_distrib,← Finset.sum_mul,← Finset.sum_mul,← Nat.cast_sum,← Nat.cast_sum,
    coeff_sum hd,coeff_sum hd,Finset.sum_const,Finset.card_range,nsmul_eq_mul,← mul_add] at he
  have hd' : (0:ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hs : 0 < u+v := pos_of_mul_pos_right (he.symm ▸ mul_pos hd' hc) (Nat.cast_nonneg _)
  refine ⟨div_nonneg hu hs.le,(div_le_iff₀ hs).mpr (by linarith),fun j => ?_⟩
  unfold areaEq
  dsimp only
  field_simp
  linear_combination (d:ℝ) * h j - he

private theorem different {o : Bool} {D : Field} (hd : 2 ≤ d) (hk : ¬ d ∣ k)
    (h : ∀ j, line (D j) (D (j+1)) = (coeff d A o j false,coeff d A o j true)) :
    ∃ i j, line (D i) (D (i+1)) ≠ line (D j) (D (j+1)) := by
  by_contra! e
  have he (j) : coeff d A o j false = coeff d A o 0 false :=
    congrArg Prod.fst ((h j).symm.trans ((e j 0).trans (h 0)))
  have hs := coeff_sum hd A o false
  exact hk ⟨coeff d A o 0 false,by
      conv_lhs => rw [← hs]
      rw [Finset.sum_congr rfl (fun i _ => he i),Finset.sum_const,Finset.card_range,
        smul_eq_mul]⟩

private theorem not_zero {a b : ℕ} {α : ℝ} (hd : 2 ≤ d) (hk : ¬ d ∣ k)
    (h : areaEq (k / (2*(d:ℝ))) α (a,b)) : α ≠ 0 := by
  rintro rfl
  have hd' : (d:ℝ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
  apply hk
  refine ⟨b,Nat.cast_injective (R := ℝ) ?_⟩
  rw [Nat.cast_mul]
  simp only [areaEq,zero_mul,add_zero] at h
  field_simp at h
  linarith

theorem parameter {lo hi : ℝ}
    (hd : 2 ≤ d) (hl : Legal T A) (ht : Tiles d T A)
    (h₀ : 2*d < k) (h₁ : k < 2*(2*d)) (h₂ : 2*k ≠ 3*(2*d)) (h₃ : 3*k ≠ 5*(2*d)) :
    ∃ orient : Bool, ∀ sign : Bool, ∀ D : Field,
      (∀ j b, count (D j) b = (table d A lo hi sign orient).num d j b) →
        ∃ α : ℝ, Parameter D (k / (2*(d:ℝ))) α := by
  obtain ⟨o,ho⟩ : ∃ o : Bool, classArea d T o ≤ classArea d T (!o) := by
    rcases le_total (classArea d T false) (classArea d T true) with he|he
    · exact ⟨false,he⟩
    · exact ⟨true,he⟩
  obtain ⟨C,hc,h⟩ := coeff_area hd hl ht o
  obtain ⟨hα,hhalf,he⟩ := normal hd (nonnegative ..) ho hc h
  obtain ⟨hr₀,hr₁,hr₂,hr₃⟩ := ratios hd h₀ h₁ h₂ h₃
  have hk := nonintegral h₀ h₁ h₂
  refine ⟨o,fun sign D hs => ?_⟩
  have el := line_coeff hd ht hs
  exact ⟨_,hr₀,hr₁,hr₂,hr₃,lt_of_le_of_ne hα (not_zero hd hk (he 0)).symm,hhalf,
    fun j => by rw [el]; exact he j,different hd hk el⟩

end Poly.Lift.Restrict
