module

public import Rounding.ScheduleGrowth

@[expose] public section

/-! All side conditions on the window and its surrounding box along
the common parameter n. The two exponential comparisons use t = n. -/

noncomputable section
namespace Rounding.Growth
open Filter

variable {d k b m l : ℕ}

theorem width (B R m : ℕ) :
    ∀ᶠ n : ℕ in atTop, B^2 + (R+1)*(n^(m+1)*n+4) ≤ n^(m+3) := by
  have ht := ((Bound.monomial (m+1)).mul Bound.linear).add_const 4 (by omega)
  have hw := (ht.const_mul ((R:ℝ)+1)).const_add ((B:ℝ)^2) (by omega)
  filter_upwards [hw.lt_pow (m+3) (by omega)] with n hn
  exact_mod_cast hn.le

theorem large (h : Degrees d k b m l) (B : ℕ) (hb : 1 ≤ B) :
    ∀ᶠ n : ℕ in atTop, (Size.mk (n^(m+3)) (n^b)).extent B (n^k) +
      2*n^b+B+B^2 ≤ outer B (n^k) := by
  have hk := h.kpos
  have hw := h.width
  have hr := h.radius
  have h₁ := (Bound.monomial (m+3)).mono (q := (k:ℤ)-1) (by omega)
  have h₂ := ((Bound.monomial b).const_mul 2).mono (q := (k:ℤ)-1) (by omega)
  have h₃ := (h₁.add h₂).add_const (2*(B:ℝ)+B^2) (by omega)
  filter_upwards [h₃.lt_pow k (by omega)] with n hn
  have hrest : n^(m+3) + 2*n^b + (2*B+B^2) ≤ n^k := by exact_mod_cast hn.le
  have hc : core B (n^k)+n^k ≤ outer B (n^k) := by
    have hh := Nat.mul_le_mul_right (n^k) (show 2*B+1 ≤ 4*B by omega)
    rw [add_mul,one_mul] at hh
    exact hh
  simp only [Size.extent]
  omega

theorem count (d B k : ℕ) :
    ∀ᶠ n : ℕ in atTop, vol d (core B (n^k)) * B < 2^n := by
  have hc := ((volume d (core_bound B k)).mul_const B).lt_exp
  filter_upwards [hc] with n hn
  exact_mod_cast hn

theorem error (h : Degrees d k b m l) (B : ℕ) :
    ∀ᶠ n : ℕ in atTop,
      (windowCount d B (n^k) (n^(m+3)) : ℝ) * ((n:ℝ)^m / (2:ℝ)^n) ≤ 1/(n:ℝ)^k := by
  have hv := (((window_bound h B).mul (Bound.monomial m)).mul (Bound.monomial k)).lt_exp
  filter_upwards [hv,eventually_gt_atTop (0:ℕ)] with n hn hn'
  rw [le_div_iff₀ (by positivity),← mul_div_assoc,div_mul_eq_mul_div,
    div_le_iff₀ (by positivity),one_mul]
  exact hn.le

theorem back (h : Degrees d k b m l) (B : ℕ) (ε : ℝ) :
    ∀ᶠ n : ℕ in atTop, diameterD d B (n^k) n ε ≤ n^l := by
  have hs := h.back
  filter_upwards [(distance_bound d B k ε).lt_pow l (by omega)] with n hn
  exact_mod_cast hn.le

theorem small (d B : ℕ) (hb : 1 ≤ b) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      Graph.avgConst B d (2*B) * (2*(1/(n:ℝ)) + 1/((n^b:ℕ):ℝ)) ≤ ε := by
  have h₁ : Bound (fun n => 1/(n:ℝ)) (-1) := by
    simpa only [pow_one,Nat.cast_one,zero_sub] using (Bound.const 1).div_pow 1
  have h₂ := ((Bound.const 1).div_natpow b).mono (q := -1) (by omega)
  have h₃ := ((h₁.const_mul 2).add h₂).const_mul (Graph.avgConst B d (2*B))
  filter_upwards [h₃.lt_const hε (by decide)] with n hn
  exact hn.le

theorem next_bound (h : Degrees d k b m l) (B : ℕ) :
    ∀ᶠ n : ℕ in atTop, (n:ℝ)^m + Graph.shiftConst B d (2*B) * (((n^b:ℕ):ℝ)+1)
      ≤ (n:ℝ)^(b+1) := by
  have h₁ := (Bound.monomial m).mono (q := b) (by exact_mod_cast h.next.le)
  have h₂ := ((natpow b).add_const 1 (by omega)).const_mul (Graph.shiftConst B d (2*B))
  filter_upwards [(h₁.add h₂).lt_pow (b+1) (by omega)] with n hn
  exact hn.le

end Rounding.Growth
