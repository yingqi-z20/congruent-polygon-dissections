module

public import Poly.DirectSixGaps

@[expose] public section

/-!
# Exact integer evaluation of the order-thirty obstructions

Each row is rescaled by its negative inverse diagonal, except for
the initial row. This leaves an upper triangular recurrence with lengths
two, four, and six. The natural numbers below are just representatives
of residues. They do not require machine word bounds.
-/

namespace Poly.DirectSix.Series.Gaps
local notation "K" => ZMod 61

def vec (x y z t : ℕ) : Fin 6 → K := ![x,y,z,t,0,0]

def scale (s i : ℕ) : K :=
  if i = 0 then 1 else -(phase (4:K) exponents (s+i))⁻¹

def coeff (s i n : ℕ) (l : Fin 6) : ℕ :=
  (scale s i * ((4:K)^(s+i))^(exponents l) / ((n-i).factorial:K)).val

def row (x y z t s i n : ℕ) : ℕ :=
  coeff s i n 0 * x^(n-i) + coeff s i n 1 * y^(n-i) +
  coeff s i n 2 * z^(n-i) + coeff s i n 3 * t^(n-i)

def run (M : ℕ → ℕ → ℕ) (d : ℕ) : ℕ :=
  let u1 := M 0 1
  let u2 := M 0 2 + u1 * M 1 2
  if d = 2 then u2 else
  let u3 := M 0 3 + u1 * M 1 3 + u2 * M 2 3
  let u4 := M 0 4 + u1 * M 1 4 + u2 * M 2 4 + u3 * M 3 4
  if d = 4 then u4 else
  let u5 := M 0 5 + u1 * M 1 5 + u2 * M 2 5 + u3 * M 3 5 + u4 * M 4 5
  M 0 6 + u1 * M 1 6 + u2 * M 2 6 + u3 * M 3 6 + u4 * M 4 6 + u5 * M 5 6

def score (x y z t : ℕ) (j : Fin 8) : ℕ :=
  run (row x y z t (start j)) (len j) % 61

/-- A lower bound of five can use short-circuit evaluation. -/
def passes (f : Fin 8 → ℕ) : Bool :=
  let n := (if f 0 = 0 then 0 else 1) + (if f 1 = 0 then 0 else 1) + (if f 2 = 0 then 0 else 1) +
    (if f 3 = 0 then 0 else 1) + (if f 4 = 0 then 0 else 1)
  let m := n + (if f 5 = 0 then 0 else 1)
  let r := m + (if f 6 = 0 then 0 else 1)
  decide (n = 5 ∨ m = 5 ∨ r = 5 ∨ r = 4 ∧ f 7 ≠ 0)

theorem row_eq (x y z t s i n : ℕ) (h : i < n) :
    (row x y z t s i n : K) = scale s i * band 4 exponents (vec x y z t) s i n := by
  have hz : (0:K)^(n-i) = 0 := zero_pow (by omega)
  simp [row,coeff,band,moment,Fin.sum_univ_succ,vec,hz]
  ring

theorem forward (M : ℕ → ℕ → K) (R : ℕ → ℕ → ℕ)
    (hr : ∀ i n, i < n → (R i n : K) = (if i = 0 then 1 else -(M i i)⁻¹) * M i n)
    (n : ℕ) :
    remainder M (n+1) =
      ∑ i ∈ Finset.range (n+1), (if i = 0 then 1 else remainder M i) * (R i (n+1):K) := by
  conv_lhs => unfold remainder lower
  refine Finset.sum_congr rfl fun i hi => ?_
  have h : i < n+1 := Finset.mem_range.mp hi
  rw [hr i _ h,steps_eq M (show i ≤ n+1-1 by omega)]
  cases i with
  | zero => simp [steps]
  | succ i =>
    simp only [steps,ite_true,ite_eq_right (Nat.succ_ne_zero _),lower_eq M (by omega : i+1 ≤ i+1)]
    ring

set_option maxHeartbeats 1000000 in
theorem run_eq (M : ℕ → ℕ → K) (R : ℕ → ℕ → ℕ)
    (hr : ∀ i n, i < n → (R i n : K) = (if i = 0 then 1 else -(M i i)⁻¹) * M i n)
    (d : ℕ) (hd : d = 2 ∨ d = 4 ∨ d = 6) :
    (run R d : K) = remainder M d := by
  have h1 := forward M R hr 0
  have h2 := forward M R hr 1
  have h3 := forward M R hr 2
  have h4 := forward M R hr 3
  have h5 := forward M R hr 4
  have h6 := forward M R hr 5
  simp [Finset.sum_range_succ] at h1 h2 h3 h4 h5 h6
  rcases hd with rfl|rfl|rfl <;> simp [run,h6,h5,h4,h3,h2,h1]

theorem eval_score (x y z t : ℕ) (j : Fin 8) :
    score x y z t j = (gain (vec x y z t) j).val := by
  have h : (run (row x y z t (start j)) (len j) : K) = gain (vec x y z t) j := by
    apply run_eq
    · intro i n hi
      rw [row_eq _ _ _ _ _ _ _ hi,band_diag]
      rfl
    · revert j
      decide +kernel
  rw [← h,ZMod.val_natCast]
  rfl

theorem passed {x y z t : ℕ} (h : passes (score x y z t)) :
    5 ≤ (Finset.univ.filter fun j => gain (vec x y z t) j ≠ 0).card := by
  simp only [passes,eval_score,ZMod.val_eq_zero] at h
  rw [Finset.card_filter,Fin.sum_univ_eight]
  simp only [ne_eq,ite_not]
  rcases of_decide_eq_true h with h|h|h|h
  · omega
  · omega
  · omega
  · rw [ite_eq_right (mt (ZMod.val_eq_zero _).mpr h.2)]
    omega

end Poly.DirectSix.Series.Gaps
