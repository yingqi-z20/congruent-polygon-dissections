module

public import Poly.OctRankBasic

@[expose] public section

/-! Packed bilinear forms for the certificate. A product of two forms is
a matrix of bits. With θ₀ = 1 the first row can also store the first column.
All finite calculations use natural-number operations in the kernel. -/

namespace Poly.HexStrip.Rows.Oct

def quad (θ : ℕ → F) (j : ℕ) := θ (j/33) * θ (j%33)

private theorem ev_small (θ : ℕ → F) {m d : ℕ} (h : m < 2^d) :
    ev θ m = ∑ j ∈ Finset.range d, if m.testBit j then θ j else 0 := by
  apply finsum_eq_sum_of_support_subset
  intro j hj
  change (if m.testBit j then θ j else 0) ≠ 0 at hj
  change j ∈ Finset.range d
  rw [Finset.mem_range]
  by_contra! he
  rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) he))] at hj
  simp at hj

private theorem ev_row (θ : ℕ → F) {y : ℕ} (h : y < 2^33) (i : ℕ) :
    ev (quad θ) (y <<< (33*i)) = θ i * ev θ y := by
  have h' : y <<< (33*i) < 2^(33*i+33) := by
    rw [Nat.shiftLeft_eq, Nat.pow_add, Nat.mul_comm y]
    exact Nat.mul_lt_mul_of_pos_left h (by positivity)
  rw [ev_small _ h', Finset.sum_range_add, ev_small _ h, Finset.mul_sum]
  have hz : (∑ j ∈ Finset.range (33*i),
      if (y <<< (33*i)).testBit j then quad θ j else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    simp [Nat.testBit_shiftLeft, (Finset.mem_range.mp hj).not_ge]
  rw [hz, zero_add]
  apply Finset.sum_congr rfl
  intro j hj
  have hj' := Finset.mem_range.mp hj
  rw [Nat.testBit_shiftLeft, Nat.add_sub_cancel_left]
  have e : quad θ (33*i+j) = θ i * θ j := by
    simp [quad, Nat.mul_add_div (by decide : 33 > 0), Nat.div_eq_of_lt hj',
      Nat.mod_eq_of_lt hj']
  simp [e, mul_ite]

private theorem ev_low (θ : ℕ → F) (hθ : θ 0 = 1) {y : ℕ} (h : y < 2^33) :
    ev (quad θ) y = ev θ y := by
  simpa [hθ] using ev_row θ h 0

def rows (x y : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => rows x y n ^^^ (if x.testBit n then y <<< (33*n) else 0)

private theorem ev_rows (θ : ℕ → F) (x : ℕ) {y : ℕ} (h : y < 2^33) (n : ℕ) :
    ev (quad θ) (rows x y n) =
      (∑ i ∈ Finset.range n, if x.testBit i then θ i else 0) * ev θ y := by
  induction n with
  | zero => simp [rows]
  | succ n ih =>
    rw [rows, ev_xor, ih, Finset.sum_range_succ, add_mul]
    cases x.testBit n <;> simp [ev_row θ h]

def mix (x y : ℕ) : ℕ :=
  if x = 0 then 0 else if x = 1 then y else
  if y = 0 then 0 else if y = 1 then x else
  if y.testBit 0 then x ^^^ rows x (y ^^^ 1) 9 else rows x y 9

theorem ev_mix (θ : ℕ → F) (hθ : θ 0 = 1) {x y : ℕ} (hx : x < 2^9) (hy : y < 2^33) :
    ev (quad θ) (mix x y) = ev θ x * ev θ y := by
  have hx' : x < 2^33 := lt_trans hx (by decide)
  have hr (z) (hz : z < 2^33) : ev (quad θ) (rows x z 9) = ev θ x * ev θ z := by
    rw [ev_rows θ x hz, ← ev_small θ hx]
  unfold mix
  split
  · subst x
    simp
  split
  · subst x
    rw [ev_low θ hθ hy, ev_one, hθ, one_mul]
  split
  · subst y
    simp
  split
  · subst y
    rw [ev_low θ hθ hx', ev_one, hθ, mul_one]
  split
  · rw [ev_xor, ev_low θ hθ hx', hr _ (Nat.xor_lt_two_pow hy (by decide)),
      ev_xor, ev_one, hθ, mul_add, mul_one, add_comm (ev θ x), add_assoc,
      CharTwo.add_self_eq_zero, add_zero]
  · exact hr y hy

def xorMap {α : Type} (xs : List α) (f : α → ℕ) : ℕ :=
  xs.foldr (fun a t => f a ^^^ t) 0

theorem ev_xorMap {α : Type} (θ : ℕ → F) (xs : List α) (f : α → ℕ) :
    ev θ (xorMap xs f) = (xs.map (fun a => ev θ (f a))).sum := by
  induction xs with
  | nil => simp [xorMap]
  | cons a xs ih =>
    change ev θ (f a ^^^ xorMap xs f) = _
    rw [ev_xor, ih]
    rfl

end Poly.HexStrip.Rows.Oct
