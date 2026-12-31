module

public import Poly.FiveCornersBounds

@[expose] public section

/-! The cost of pulling a vertex back by a 60° or 120° turn. The
required two trigonometric inequalities follow exactly from the triple
angle formula. No approximation to π is used. -/

noncomputable section
namespace Poly.FiveCorners
open Set Hepta Complex TwoCenters.Gap
open scoped ComplexConjugate Real
variable {n : ℕ} {j : ℤ} {x z v : ℂ} {t : ℝ}

theorem normal_support (hn : 3 ≤ n) (ho : Odd n) (hv : v^n = -1) (hz : z ∈ frame n 1) :
    (z*conj v).re ≤ Real.cos (alpha n) := by
  have hw : -v ∈ crown n 1 := by
    change (-v)^n = 1^n
    rw [neg_eq_neg_one_mul v,mul_pow,ho.neg_one_pow,hv,neg_mul_neg,one_mul,one_pow]
  let f := reCLM.toLinearMap.comp (LinearMap.mulRight ℝ (conj v))
  have hs : crown n 1 ⊆ {x | f x ≤ Real.cos (alpha n)} := by
    intro y hy
    have h := Metric.dist_le_diam_of_mem (frame_bounded ho.pos)
      (subset_convexHull ℝ _ hy) (subset_convexHull ℝ _ hw)
    have h' := pow_le_pow_left₀ dist_nonneg h 2
    rw [dist_eq_norm,Complex.sq_norm,normSq_sub,← Complex.sq_norm y,← Complex.sq_norm (-v),
       crown_unit ho.pos norm_one hy,crown_unit ho.pos norm_one hw,map_neg,mul_neg,neg_re,
       diameter hn ho,s] at h'
    change (y*conj v).re ≤ Real.cos (2*theta n)
    rw [Real.cos_two_mul]
    linarith
  exact convexHull_min hs (convex_halfSpace_le f.isLinear _) hz

private theorem normal_shift (hn : 3 ≤ n) (hcop : Nat.Coprime n 6) (j : ℤ) :
    ∃ r : ℝ, (cis r * coeff (-j))^n = -1 ∧ Real.cos r = Real.cos ((3-j)*alpha n / 3) := by
  have h₂ := Nat.coprime_two_right.mp (hcop.coprime_dvd_right (by decide : 2 ∣ 6))
  obtain ⟨k,hk⟩ := h₂
  have h₃ : (n:ℤ)%3 ≠ 0 := fun h =>
    Nat.not_coprime_of_dvd_of_dvd (by decide : 1 < 3) (by omega) (by decide) hcop
  obtain ⟨a,b,ha,hb⟩ : ∃ a b : ℤ, (a = 1 ∨ a = -1) ∧ (n:ℤ) = 6*b-a := by
    by_cases h : (n:ℤ)%6 = 1
    · exact ⟨-1,n/6,.inr rfl,by omega⟩
    · exact ⟨1,n/6+1,.inl rfl,by omega⟩
  let r := a*((3-j)*alpha n / 3)
  refine ⟨r,?_,?_⟩
  · have hb' : (n:ℝ) = 6*b-a := by exact_mod_cast hb
    have he : (n:ℝ) * (r+(-j:ℝ)*π/3) = a*π+(-b*j:ℤ)*(2*π) := by
      unfold r
      push_cast
      linear_combination (a:ℝ)*(3-j)/3 * (alpha_mul hn) - (j:ℝ)*π/3 * hb'
    rw [coeff,Int.cast_neg,← cis_add,cis,← exp_natCast_mul,← mul_assoc,← ofReal_natCast,
      ← ofReal_mul,he,ofReal_add,add_mul,exp_add]
    have hp : exp (↑((-b*j:ℤ) * (2*π)) * I) = 1 := by
      rw [show (↑((-b*j:ℤ) * (2*π)):ℂ) * I = (-b*j:ℤ) * (2*π*I) by push_cast; ring,
        exp_intCast_mul,exp_two_pi_mul_I,one_zpow]
    rw [hp,mul_one]
    rcases ha with rfl | rfl
    · simp [exp_pi_mul_I]
    · simp [exp_neg,exp_pi_mul_I]
  · rcases ha with rfl | rfl <;> simp [r]

theorem pull_bound (hn : 3 ≤ n) (hcop : Nat.Coprime n 6)
    (hx : x ∈ crown n 1) (hz : spin t (-j) x ∈ frame n 1) :
    Real.cos ((3-j)*alpha n/3) - Real.cos (alpha n) ≤ |t| * ‖1-coeff j‖ := by
  have ho := Nat.coprime_two_right.mp (hcop.coprime_dvd_right (by decide : 2 ∣ 6))
  obtain ⟨r,hr,he⟩ := normal_shift hn hcop j
  let y := coeff (-j)*x
  let v := cis r*y
  have hv : v^n = -1 := by
    unfold v y
    rw [← mul_assoc,mul_pow,hr,show x^n = 1^n from hx,one_pow,mul_one]
  have hy : ‖y‖ = 1 := by rw [show y = coeff (-j)*x from rfl,norm_mul,coeff_norm,
    crown_unit ho.pos norm_one hx,one_mul]
  have hv' : ‖v‖ = 1 := by rw [show v = cis r*y from rfl,norm_mul,cis_norm,hy,one_mul]
  have hr' : (y*conj v).re = Real.cos r := by
    unfold v
    rw [map_mul,mul_left_comm,unit_prod hy,mul_one,conj_re,cis,exp_ofReal_mul_I_re]
  have h₁ := normal_support hn ho hv hz
  have h₂ := Complex.re_le_norm ((y-spin t (-j) x)*conj v)
  rw [norm_mul,norm_conj,hv',mul_one,sub_mul,sub_re,hr',he] at h₂
  have h₃ : ‖y-spin t (-j) x‖ = |t| * ‖1-coeff j‖ := by
    rw [show y-spin t (-j) x = -(t:ℂ)*conj (1-coeff j) by
      rw [map_sub,map_one,← coeff_neg]
      unfold y spin
      ring,norm_mul,norm_neg,norm_real,Real.norm_eq_abs,norm_conj]
  linarith

private theorem trig_gap {a : ℝ} (ha : 0 < a) (ha' : a < π/2) :
    ((1 - Real.cos a) < 2*(Real.cos (2*a/3) - Real.cos a)) ∧
    (Real.sqrt 3*(1 - Real.cos a) < 2*(Real.cos (a/3) - Real.cos a)) := by
  let c := Real.cos (a/3)
  have hc : Real.sqrt 3 < 2*c := by
    have h := Real.cos_lt_cos_of_nonneg_of_le_pi (by linarith : 0 ≤ a/3)
      (by linarith [Real.pi_pos] : π/6 ≤ π) (by linarith)
    rw [Real.cos_pi_div_six] at h
    unfold c
    linarith
  have hc' : 0 < 1-c := by
    have h := Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl
      (by linarith [Real.pi_pos] : a/3 ≤ π) (by linarith : 0 < a/3)
    rw [Real.cos_zero] at h
    exact sub_pos.mpr h
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  have hs' := Real.sqrt_nonneg 3
  have hs₂ : 0 < 2 - Real.sqrt 3 := by nlinarith
  have h₁ : 0 < 4*c^2-3 := by nlinarith
  have h₂ : 0 < (1+2*c)^2-(4+2*Real.sqrt 3) := by nlinarith
  have he : Real.cos a = 4*c^3-3*c := by
    simpa only [show 3*(a/3) = a by ring] using Real.cos_three_mul (a/3)
  rw [he,show 2*a/3 = 2*(a/3) by ring,Real.cos_two_mul]
  change 1-(4*c^3-3*c) < 2*(2*c^2-1-(4*c^3-3*c)) ∧
    Real.sqrt 3*(1-(4*c^3-3*c)) < 2*(c-(4*c^3-3*c))
  constructor
  · linarith [mul_pos hc' h₁]
  · have hp := mul_pos hc' (mul_pos hs₂ h₂)
    have he' := congrArg (fun y => 2*(1-c)*y) hs
    linarith

theorem coeff_one : ‖1-coeff 1‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one,Complex.sq_norm,normSq_sub,
    ← Complex.sq_norm (coeff 1),coeff_norm,normSq_one,one_mul,conj_re,coeff,cis,
    exp_ofReal_mul_I_re,Int.cast_one,one_mul,Real.cos_pi_div_three]
  norm_num

/-- Each of the last two placements touching a vertex forces w < 2.
This lemma does not require a tiling or a boundary regularity assumption. -/
theorem width_of_contact (hn : 3 ≤ n) (hcop : Nat.Coprime n 6)
    (hj : j = 1 ∨ j = 2) (hx : x ∈ crown n 1) (hz : spin t (-j) x ∈ frame n 1) :
    1 - Real.cos (alpha n) < 2*|t| := by
  have hα := alpha_pos hn
  have hα' : alpha n < π/2 := by
    have hb : (3:ℝ) ≤ n := by exact_mod_cast hn
    nlinarith [alpha_mul hn]
  obtain ⟨h₁,h₂⟩ := trig_gap hα hα'
  have h := pull_bound hn hcop hx hz
  rcases hj with rfl|rfl
  · rw [Int.cast_one,show (3:ℝ)-1 = 2 by norm_num,coeff_one] at h
    linarith
  · have he : ‖1-coeff 2‖ = Real.sqrt 3 := by
      rw [← coeff_two,Real.sqrt_sq_eq_abs,abs_of_nonneg (norm_nonneg _)]
    rw [Int.cast_ofNat,show (3:ℝ)-2 = 1 by norm_num,one_mul,he] at h
    apply lt_of_mul_lt_mul_left _ (Real.sqrt_nonneg 3)
    linarith

end Poly.FiveCorners
