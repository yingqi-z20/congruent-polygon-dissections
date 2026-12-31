module

public import Rounding.Basic
public import Mathlib.Analysis.SpecificLimits.Normed

@[expose] public section

/-! Elementary bounds on integer powers along positive integer arguments.
Exponents can be negative, so the same rules also apply to error terms.
A coefficient never has to be carried into the choice of the exponents. -/

noncomputable section
namespace Rounding.Growth
open Filter

def Bound (f : ℕ → ℝ) (p : ℤ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop, |f n| ≤ C * (n : ℝ)^p

namespace Bound
variable {p q : ℤ} {f g : ℕ → ℝ}

theorem const (a : ℝ) : Bound (fun _ => a) 0 :=
  ⟨|a|,abs_nonneg _,Eventually.of_forall (fun _ => by simp)⟩

theorem zp (k : ℤ) : Bound (fun n => (n:ℝ)^k) k := by
  refine ⟨1,zero_le_one,?_⟩
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  have h := zpow_pos (Nat.cast_pos.mpr hn : 0 < (n:ℝ)) k
  rw [abs_of_pos h,one_mul]

theorem monomial (k : ℕ) : Bound (fun n => (n:ℝ)^k) k := by
  simpa only [zpow_natCast] using zp (k:ℤ)

theorem linear : Bound (fun n => (n:ℝ)) 1 := by
  simpa only [zpow_one] using zp 1

theorem mono (h : Bound f p) (hp : p ≤ q) : Bound f q := by
  obtain ⟨C,hC,h⟩ := h
  refine ⟨C,hC,?_⟩
  filter_upwards [h,eventually_ge_atTop (1:ℕ)] with n hn h₁
  exact hn.trans (mul_le_mul_of_nonneg_left
    (zpow_le_zpow_right₀ (by exact_mod_cast h₁ : 1 ≤ (n:ℝ)) hp) hC)

theorem add (h : Bound f p) (k : Bound g p) :
    Bound (fun n => f n + g n) p := by
  obtain ⟨C,hC,h⟩ := h
  obtain ⟨D,hD,k⟩ := k
  refine ⟨C+D,add_nonneg hC hD,?_⟩
  filter_upwards [h,k] with n h₁ h₂
  rw [add_mul]
  exact (abs_add_le _ _).trans (add_le_add h₁ h₂)

theorem mul (h : Bound f p) (k : Bound g q) :
    Bound (fun n => f n * g n) (p+q) := by
  obtain ⟨C,hC,h⟩ := h
  obtain ⟨D,hD,k⟩ := k
  refine ⟨C*D,mul_nonneg hC hD,?_⟩
  filter_upwards [h,k,eventually_gt_atTop (0:ℕ)] with n h₁ h₂ hn
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  rw [abs_mul,zpow_add₀ hn'.ne',mul_mul_mul_comm C]
  exact mul_le_mul h₁ h₂ (abs_nonneg _) (mul_nonneg hC (zpow_pos hn' _).le)

theorem pow (h : Bound f p) (k : ℕ) :
    Bound (fun n => (f n)^k) (p*k) := by
  obtain ⟨C,hC,h⟩ := h
  refine ⟨C^k,pow_nonneg hC _,?_⟩
  filter_upwards [h] with n hn
  rw [abs_pow,zpow_mul,zpow_natCast,← mul_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) hn _

theorem mul_const (h : Bound f p) (a : ℝ) :
    Bound (fun n => f n * a) p := by
  simpa only [add_zero] using h.mul (const a)

theorem const_mul (h : Bound f p) (a : ℝ) :
    Bound (fun n => a * f n) p := by
  simpa only [zero_add] using (const a).mul h

theorem div_const (h : Bound f p) (a : ℝ) :
    Bound (fun n => f n / a) p := by
  simpa only [div_eq_mul_inv] using h.mul_const a⁻¹

theorem div_pow (h : Bound f p) (k : ℕ) :
    Bound (fun n => f n / (n:ℝ)^k) (p-k) := by
  simpa only [zpow_neg,zpow_natCast,div_eq_mul_inv,sub_eq_add_neg] using
    h.mul (zp (-(k:ℤ)))

theorem add_const (h : Bound f p) (a : ℝ) (hp : 0 ≤ p) :
    Bound (fun n => f n + a) p :=
  h.add ((const a).mono hp)

theorem const_add (h : Bound f p) (a : ℝ) (hp : 0 ≤ p) :
    Bound (fun n => a + f n) p :=
  ((const a).mono hp).add h

theorem ceil (h : Bound f p) (hp : 0 ≤ p) :
    Bound (fun n => (⌈f n⌉₊:ℝ)) p := by
  obtain ⟨C,hC,h⟩ := h
  refine ⟨C+1,by positivity,?_⟩
  filter_upwards [h,eventually_ge_atTop (1:ℕ)] with n hn h₁
  rw [abs_of_nonneg (Nat.cast_nonneg _),add_mul,one_mul]
  exact (Nat.cast_le.mpr (Nat.ceil_mono (le_abs_self _))).trans
    ((Nat.ceil_lt_add_one (abs_nonneg _)).le.trans (add_le_add hn
      (one_le_zpow₀ (by exact_mod_cast h₁ : 1 ≤ (n:ℝ)) hp)))

theorem lt_mul_zpow (h : Bound f p) {a : ℝ} (ha : 0 < a) (hp : p < q) :
    ∀ᶠ n : ℕ in atTop, f n < a * (n:ℝ)^q := by
  obtain ⟨C,_,h⟩ := h
  filter_upwards [h,eventually_ge_atTop (1:ℕ),
    tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (C/a))] with n hn h₁ hca
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast h₁
  have hn₀ := zero_lt_one.trans_le hn'
  have h' : C < a * (n:ℝ) := (div_lt_iff₀ ha).mp hca |>.trans_eq (mul_comm _ _)
  calc
    _ ≤ C * (n:ℝ)^p := (le_abs_self _).trans hn
    _ < a * (n:ℝ) * (n:ℝ)^p := mul_lt_mul_of_pos_right h' (zpow_pos hn₀ p)
    _ = a * (n:ℝ)^(p+1) := by rw [zpow_add_one₀ hn₀.ne',mul_assoc,mul_comm (n:ℝ)]
    _ ≤ _ := mul_le_mul_of_nonneg_left (zpow_le_zpow_right₀ hn' (by omega)) ha.le

theorem lt_zpow (h : Bound f p) (hp : p < q) :
    ∀ᶠ n : ℕ in atTop, f n < (n:ℝ)^q := by
  simpa only [one_mul] using h.lt_mul_zpow zero_lt_one hp

theorem lt_pow (h : Bound f p) (k : ℕ) (hp : p < k) :
    ∀ᶠ n : ℕ in atTop, f n < (n:ℝ)^k := by
  simpa only [zpow_natCast] using h.lt_zpow hp

theorem lt_const (h : Bound f p) {a : ℝ} (ha : 0 < a) (hp : p < 0) :
    ∀ᶠ n : ℕ in atTop, f n < a := by
  simpa only [zpow_zero,mul_one] using h.lt_mul_zpow ha hp

theorem lt_exp (h : Bound f p) :
    ∀ᶠ n : ℕ in atTop, f n < (2:ℝ)^n := by
  obtain ⟨C,_,h⟩ := h.mono (show p ≤ (p.toNat : ℤ) by omega)
  have hc := (tendsto_pow_const_div_const_pow_of_one_lt p.toNat
    (by norm_num : (1:ℝ) < 2)).const_mul C
  have hv := hc.eventually_lt_const (by simp : C*0 < 1)
  filter_upwards [h,hv] with n hn h'
  rw [zpow_natCast] at hn
  change C * ((n:ℝ)^p.toNat / 2^n) < 1 at h'
  rw [← mul_div_assoc,div_lt_one (by positivity)] at h'
  exact lt_of_le_of_lt ((le_abs_self _).trans hn) h'

end Bound
end Rounding.Growth
