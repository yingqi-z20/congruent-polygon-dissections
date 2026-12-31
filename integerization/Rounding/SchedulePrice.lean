module

public import Rounding.ScheduleGrowth

@[expose] public section

/-! Each of the five contributions to the price has degree at most
3db − 3. The required right hand side is at least n^(3db − 2).
We use the actual volume, keeping both estimates on it explicit. -/

noncomputable section
namespace Rounding.Growth
open Filter

variable {d k b m l : ℕ}

theorem moment_bound (h : Degrees d k b m l) (B R : ℕ) :
    Bound (fun n => momentBound d B R (n^b) ((n:ℝ)^m) (1/(n:ℝ)^k)
      (windowCount d B (n^k) (n^(m+3))) (fringeCount d B (n^k) (n^(m+3))))
      (2*((d*b : ℕ):ℤ)-3) := by
  have hx := volume_bound d b
  have hv := ((window_bound h B).mul_const B).mul_const d
  have ho := (((fringe_bound h B).mul_const B).mul_const d).mul_const (2*(B:ℝ))
  have h₁ := (((hv.mul (Bound.monomial m)).mul_const
    (d * (4*R) * (2*R+1)^d : ℝ)).mul hx).div_natpow b
  have h₂ := (hv.mul ((Bound.const 1).div_pow k)).mul hx
  have h₃ := ho.mul hx
  unfold momentBound
  refine Bound.add (Bound.add ?_ ?_) ?_
  · have := h.packed
    exact h₁.mono (by omega)
  · have := h.repair
    exact h₂.mono (by omega)
  · have := h.fringe
    exact h₃.mono (by omega)

theorem price_bound (h : Degrees d k b m l) (B R : ℕ) (ε : ℝ) :
    Bound (fun n => priceBound d B R (n^b) (n^l) (diameterD d B (n^k) n ε)
      ((n:ℝ)^m) (1/(n:ℝ)^k) (windowCount d B (n^k) (n^(m+3)))
      (fringeCount d B (n^k) (n^(m+3)))) (3*((d*b : ℕ):ℤ)-3) := by
  have hx := volume_bound d b
  have hc := (hx.mul_const d).mul_const B
  have hp := ((hx.mul_const ((B:ℝ)^2)).mul_const (2*(B:ℝ))).mul_const B
  have hv := (window_bound h B).mul_const (2*(B:ℝ))
  have hs := (natpow l).const_mul (2*(B:ℝ))
  have ht := (hp.mul (distance_bound d B k ε)).div_natpow l
  have h₁ := h.segment
  have h₂ := h.returnPath
  let e := 2*((d*b : ℕ):ℤ) - ((d*k : ℕ):ℤ) - 3
  have hsum := (hs.mono (q := e) (by unfold e; omega)).add (ht.mono (by unfold e; omega))
  have hmain := (hc.mul hv).mul hsum
  have herror := hp.mul (moment_bound h B R)
  unfold priceBound
  exact (hmain.mono (by unfold e; omega)).add (herror.mono (by omega))

theorem energy (h : Degrees d k b m l) (B R : ℕ) (ε : ℝ) :
    ∀ᶠ n : ℕ in atTop, priceBound d B R (n^b) (n^l) (diameterD d B (n^k) n ε)
      ((n:ℝ)^m) (1/(n:ℝ)^k) (windowCount d B (n^k) (n^(m+3)))
      (fringeCount d B (n^k) (n^(m+3))) ≤
      (1/(n:ℝ))^2 * (vol d (n^b) : ℝ)^3 := by
  have hprice := (price_bound h B R ε).lt_zpow
    (q := 3*((d*b : ℕ):ℤ)-2) (by omega)
  filter_upwards [hprice,eventually_gt_atTop (0:ℕ)] with n hn hn'
  have ha := (Nat.cast_pos.mpr hn' : 0 < (n:ℝ)).ne'
  apply hn.le.trans
  have hl := pow_le_pow_left₀ (by positivity) (volume_lower d b n) 3
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hl (sq_nonneg (1/(n:ℝ))))
  rw [zpow_sub₀ ha,mul_comm (3:ℤ),zpow_mul,zpow_natCast,zpow_ofNat,zpow_ofNat,div_pow]
  exact le_of_eq (by ring)

theorem fringe (h : Degrees d k b m l) (B : ℕ) :
    ∀ᶠ n : ℕ in atTop, (fringeCount d B (n^k) (n^(m+3)) : ℝ) * (2*B) * B ≤
      1/(n:ℝ) * vol d (n^b) := by
  have hf := ((fringe_bound h B).mul_const (2*(B:ℝ))).mul_const B
  have h₁ := h.fringe
  have hf' := hf.lt_zpow (q := ((d*b : ℕ):ℤ)-1) (by omega)
  filter_upwards [hf',eventually_gt_atTop (0:ℕ)] with n hn hn'
  have ha := (Nat.cast_pos.mpr hn' : 0 < (n:ℝ)).ne'
  apply hn.le.trans
  rw [zpow_sub₀ ha,zpow_natCast,zpow_one,div_eq_inv_mul,one_div]
  exact mul_le_mul_of_nonneg_left (volume_lower d b n) (by positivity)

end Rounding.Growth
