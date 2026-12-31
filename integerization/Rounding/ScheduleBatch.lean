module

public import Rounding.SchedulePrice
public import Rounding.ScheduleWindow

@[expose] public section

/-! Feasibility of a single batch, including all rounding and margin
conditions. The base n may be increased arbitrarily after the threshold. -/

noncomputable section
namespace Rounding.Growth
open Filter

variable {d k b m l : ℕ}

theorem good (h : Degrees d k b m l) (B R : ℕ) (ε : ℝ)
    (hB : 1 ≤ B) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, Good d B (n^k) R ⟨n^(m+3),n^b⟩ ((n:ℝ)^m) ((n:ℝ)^(b+1)) ε
      (n^(m+1)) n (n^l) (1/(n:ℝ)^k) (1/(n:ℝ)) := by
  have hk := h.kpos
  have hs := (Bound.monomial m).lt_mul_zpow hε (q := ((m+1:ℕ):ℤ)) (by omega)
  have hη := (Bound.const 1).div_pow k
  have ht := hη.lt_const zero_lt_one (by omega)
  have hc := hη.lt_const (half_pos hε) (by omega)
  filter_upwards [eventually_ge_atTop B,eventually_ge_atTop R,hs,
    width B R m,large h B hB,count d B k,error h B,ht,hc,back h B ε,
    energy h B R ε,fringe h B,small d B h.bpos hε,next_bound h B]
    with n hn hR hslow hw hl hcount herr htiny hclose hback hp hf hsmall hnxt
  have hn₀ : 0 < n := hB.trans hn
  have hr : n ≤ n^b := Nat.le_self_pow (Nat.ne_of_gt h.bpos) _
  have hslow' : (n:ℝ)^m ≤ ε * ((n^(m+1):ℕ):ℝ) := by
    simpa only [zpow_natCast,Nat.cast_pow] using hslow.le
  exact ⟨by positivity,hε,Nat.pow_pos hn₀,hslow',hw,hl,hn.trans hr,hR.trans hr,
    hcount,herr,htiny,hclose.le,by positivity,by positivity,Nat.pow_pos hn₀,hback,hp,hf,
    hsmall,hnxt⟩

theorem feasible (h : Degrees d k b m l) (B R : ℕ) (ε : ℝ)
    (hB : 1 ≤ B) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      FeasibleSize d B (n^k) R ⟨n^(m+3),n^b⟩ ((n:ℝ)^m) ((n:ℝ)^(b+1)) ε := by
  filter_upwards [good h B R ε hB hε] with n hn
  exact ⟨_,_,_,_,_,hn⟩

end Rounding.Growth
