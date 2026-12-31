module

public import Poly.DirectSixWave

@[expose] public section

/-!
# Consecutive vanishing modes

A coefficient of order d shifts the frequency by d. Between consecutive
vanishing phases we can eliminate all the intermediate coefficients.
If the final scalar is nonzero, the endpoint mode contributes to the rank.
-/

noncomputable section
namespace Poly.DirectSix.Series
open Matrix PowerSeries

variable {p k m : ℕ} [Fact p.Prime]
local notation "K" => ZMod p
local notation "S" => PowerSeries K

def linear (r : K) (w : Fin k → K) (j : Fin m) (i : Fin k) := r^j.val * w i

def track (r : K) (s : ℕ) (a : ℕ → K) (l : ℕ) (j : Fin m) :=
  wave r (s+l) j * a l

theorem response_track {r : K} (hr : r^m = 1) (b : Fin k → ℕ) (w : Fin k → K)
    (s : ℕ) (a : ℕ → K) (j : Fin m) (n l : ℕ) (hl : l ≤ n) :
    response b (linear r w) (track r s a) j n l =
      wave r (s+n) j * (a l * moment r b w (s+l) (n-l)) := by
  unfold response linear track moment
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hw : wave r (s+n) j = wave r (s+l) j * (r^j.val)^(n-l) := by
    rw [show s+n = s+l+(n-l) by omega,wave_add]
    unfold wave
    rw [← pow_mul r (n-l),Nat.mul_comm (n-l),pow_mul]
  rw [wave_shift hr,hw,mul_pow (r^j.val)]
  ring

section Elimination
variable {F : Type} [Field F] (M : ℕ → ℕ → F)

def lower (a : ℕ → F) (n : ℕ) : F := ∑ i ∈ Finset.range n, a i * M i n

def steps : ℕ → ℕ → F
  | 0 => fun _ => 1
  | n+1 => fun i => if i = n+1 then -(lower M (steps n) (n+1) / M (n+1) (n+1))
    else steps n i

def remainder (d : ℕ) : F := lower M (steps M (d-1)) d

theorem steps_eq {d n : ℕ} (hn : n ≤ d) :
    steps M d n = steps M n n := by
  induction d,hn using Nat.le_induction with
  | base => rfl
  | succ d hd ih => simpa only [steps,ite_eq_right (show n ≠ d+1 by omega)] using ih

theorem lower_eq {n d : ℕ} (hd : n ≤ d+1) :
    lower M (steps M d) n = remainder M n := by
  refine Finset.sum_congr rfl fun i hi => ?_
  have hil := Finset.mem_range.mp hi
  rw [steps_eq M (show i ≤ d by omega),steps_eq M (show i ≤ n-1 by omega)]

theorem residual_eq {d n : ℕ} (hn : n ≤ d) (h0 : M 0 0 = 0)
    (hd : M d d = 0) (hi : ∀ i, 0 < i → i < d → M i i ≠ 0) :
    ∑ l ∈ Finset.range (n+1), steps M d l * M l n =
      if n = d then remainder M d else 0 := by
  rw [Finset.sum_range_succ]
  change lower M (steps M d) n + _ = _
  rw [lower_eq _ (by omega : n ≤ d+1)]
  by_cases h : n = d
  · subst n
    simp [hd]
  rw [ite_eq_right h,steps_eq M hn]
  cases n with
  | zero => simp [h0,remainder,lower]
  | succ n =>
    simp only [steps,ite_true,neg_mul,div_mul_cancel₀ _ (hi (n+1) (by omega) (by omega))]
    exact add_neg_cancel _
end Elimination

def band (r : K) (b : Fin k → ℕ) (w : Fin k → K) (s i n : ℕ) : K :=
  moment r b w (s+i) (n-i)

@[simp] theorem band_diag (r : K) (b : Fin k → ℕ) (w : Fin k → K) (s i : ℕ) :
    band r b w s i i = phase r b (s+i) := by simp [band]

theorem gap_reaches {r : K} (hr : r^m = 1) (b : Fin k → ℕ) {w : Fin k → K}
    {v : Fin m → Fin k → S} (hv : ∀ j i, ExpTo (linear r w j i) (v j i))
    (s d : ℕ) (hp : d < p) (t : Fin m) (ht : (s+d)%m = t.val)
    (h0 : phase r b s = 0) (hd : phase r b t = 0)
    (hg : ∀ l, 0 < l → l < d → phase r b (s+l) ≠ 0) :
    Reaches (indexed m b v) r t (remainder (band r b w s) d) := by
  let M := band r b w s
  let a := steps M d
  refine ⟨d, input (track r s a), fun j n hn => ?_⟩
  rw [output (n:=n) hv _ _ _ (by omega)]
  have hv' : M d d = 0 := by rw [show M d d = _ from band_diag .., phase_mod hr,ht,hd]
  have eq := residual_eq M hn (by simp [M,h0]) hv' (by simpa [M] using hg)

  calc
    _ = wave r (s+n) j * ∑ l ∈ Finset.range (n+1), steps M d l * M l n := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun l hl =>
        response_track hr b w s a j n l (Nat.le_of_lt_succ (Finset.mem_range.mp hl))
    _ = _ := by
      rw [eq]
      split
      · next he => subst n; rw [wave_mod hr (s+d),ht]
      · exact mul_zero _

end Poly.DirectSix.Series
