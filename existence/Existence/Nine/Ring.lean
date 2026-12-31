module

public import Existence.Arith.SZ
public import Hepta.Regular
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Tactic.LinearCombination

/-!
Exact arithmetic in `ℤ[U]` for `U = e^{2πi/9}`, in the power basis
`1, U, …, U^5`, reduced with `U^6 = -1 - U^3`.

Real parts are compared through `u = U + U⁻¹ = 2 cos (2π/9)`, the root of
`u^3 - 3u + 1` in `(1, 2)`. Twice the real part of `x` is `A + B u + C u^2`
with integer `A, B, C` computed from the coordinates. A rational bracket
`L/Q < u < (L+1)/Q` decides the sign whenever the rounding error is small.
All computations used by the kernel are on `Nat` literals.
-/

@[expose] public section

namespace Existence.Nine
open Complex

noncomputable def U : ℂ := Hepta.root 9

theorem U_prim : IsPrimitiveRoot U 9 := Hepta.root_primitive (by norm_num)

theorem U_pow_nine : U ^ 9 = 1 := U_prim.pow_eq_one

theorem U_ne_zero : U ≠ 0 := U_prim.ne_zero (by norm_num)

theorem U_cyc : U ^ 6 + U ^ 3 + 1 = 0 := by
  have h3 : U ^ 3 ≠ 1 := U_prim.pow_ne_one_of_pos_of_lt (by norm_num) (by norm_num)
  have h : (U ^ 3 - 1) * (U ^ 6 + U ^ 3 + 1) = 0 := by
    linear_combination U_pow_nine
  rcases mul_eq_zero.mp h with h | h
  · exact absurd (sub_eq_zero.mp h) h3
  · exact h

theorem norm_U : ‖U‖ = 1 := Hepta.cis_norm _

theorem U_mul_conj : U * (starRingEnd ℂ) U = 1 := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_U]
  simp

/-- `conj U = U⁻¹ = U^8 = -U^2 - U^5`. -/
theorem conj_U : (starRingEnd ℂ) U = -U ^ 2 - U ^ 5 := by
  apply mul_left_cancel₀ U_ne_zero
  rw [U_mul_conj]
  linear_combination U_cyc

/-- Coordinates of an element of `ℤ[U]` in the basis `1, …, U^5`. -/
structure Z6 where
  c0 : SZ
  c1 : SZ
  c2 : SZ
  c3 : SZ
  c4 : SZ
  c5 : SZ

namespace Z6

noncomputable def eval (x : Z6) : ℂ :=
  (x.c0.val : ℂ) + x.c1.val * U + x.c2.val * U ^ 2 + x.c3.val * U ^ 3 +
    x.c4.val * U ^ 4 + x.c5.val * U ^ 5

def zero : Z6 := ⟨.zero, .zero, .zero, .zero, .zero, .zero⟩
def one : Z6 := ⟨.ofNat 1, .zero, .zero, .zero, .zero, .zero⟩

@[inline] def add (x y : Z6) : Z6 :=
  ⟨x.c0.add y.c0, x.c1.add y.c1, x.c2.add y.c2, x.c3.add y.c3, x.c4.add y.c4, x.c5.add y.c5⟩
@[inline] def sub (x y : Z6) : Z6 :=
  ⟨x.c0.sub y.c0, x.c1.sub y.c1, x.c2.sub y.c2, x.c3.sub y.c3, x.c4.sub y.c4, x.c5.sub y.c5⟩
@[inline] def neg (x : Z6) : Z6 :=
  ⟨x.c0.neg, x.c1.neg, x.c2.neg, x.c3.neg, x.c4.neg, x.c5.neg⟩
@[inline] def smul (k : Nat) (x : Z6) : Z6 :=
  ⟨x.c0.smul k, x.c1.smul k, x.c2.smul k, x.c3.smul k, x.c4.smul k, x.c5.smul k⟩
/-- Multiplication by an integer given as a pair. -/
@[inline] def zmul (k : SZ) (x : Z6) : Z6 :=
  ⟨k.mul x.c0, k.mul x.c1, k.mul x.c2, k.mul x.c3, k.mul x.c4, k.mul x.c5⟩
/-- Multiplication by `U`. -/
@[inline] def rot1 (x : Z6) : Z6 := ⟨x.c5.neg, x.c0, x.c1, x.c2.sub x.c5, x.c3, x.c4⟩
/-- Multiplication by `U^k`. -/
def rot : Nat → Z6 → Z6
  | 0, x => x
  | k + 1, x => rot1 (rot k x)
/-- Complex conjugation. -/
@[inline] def bar (x : Z6) : Z6 :=
  ⟨x.c0.sub x.c3, x.c2.neg, x.c1.neg, x.c3.neg, x.c5.sub x.c2, x.c4.sub x.c1⟩
/-- Ring multiplication. -/
def mul (x y : Z6) : Z6 :=
  ((((((zmul x.c0 y).add (zmul x.c1 (rot 1 y))).add (zmul x.c2 (rot 2 y))).add
    (zmul x.c3 (rot 3 y))).add (zmul x.c4 (rot 4 y))).add (zmul x.c5 (rot 5 y)))
/-- Normalize every coordinate. Used to keep kernel numbers small. -/
@[inline] def norm (x : Z6) : Z6 :=
  ⟨x.c0.norm, x.c1.norm, x.c2.norm, x.c3.norm, x.c4.norm, x.c5.norm⟩
/-- Exact equality of coordinates, as integers. -/
@[inline] def beq (x y : Z6) : Bool :=
  x.c0.beq y.c0 && x.c1.beq y.c1 && x.c2.beq y.c2 && x.c3.beq y.c3 &&
    x.c4.beq y.c4 && x.c5.beq y.c5

@[simp] theorem eval_zero : zero.eval = 0 := by simp [zero, eval]
@[simp] theorem eval_one : one.eval = 1 := by simp [one, eval]

@[simp] theorem eval_add (x y : Z6) : (add x y).eval = x.eval + y.eval := by
  simp only [add, eval, SZ.val_add]; push_cast; ring

@[simp] theorem eval_sub (x y : Z6) : (sub x y).eval = x.eval - y.eval := by
  simp only [sub, eval, SZ.val_sub]; push_cast; ring

@[simp] theorem eval_neg (x : Z6) : (neg x).eval = -x.eval := by
  simp only [neg, eval, SZ.val_neg]; push_cast; ring

@[simp] theorem eval_smul (k : Nat) (x : Z6) : (smul k x).eval = k * x.eval := by
  simp only [smul, eval, SZ.val_smul]; push_cast; ring

@[simp] theorem eval_zmul (k : SZ) (x : Z6) : (zmul k x).eval = k.val * x.eval := by
  simp only [zmul, eval, SZ.val_mul]; push_cast; ring

@[simp] theorem eval_rot1 (x : Z6) : (rot1 x).eval = U * x.eval := by
  simp only [rot1, eval, SZ.val_neg, SZ.val_sub]; push_cast
  linear_combination (-(x.c5.val : ℂ)) * U_cyc

@[simp] theorem eval_rot (k : Nat) (x : Z6) : (rot k x).eval = U ^ k * x.eval := by
  induction k with
  | zero => simp [rot]
  | succ k ih => rw [rot, eval_rot1, ih]; ring

@[simp] theorem eval_norm (x : Z6) : (norm x).eval = x.eval := by
  simp [norm, eval]

@[simp] theorem eval_mul (x y : Z6) : (mul x y).eval = x.eval * y.eval := by
  simp only [mul, eval_add, eval_zmul, eval_rot]
  simp only [eval]; ring

theorem eval_of_beq {x y : Z6} (h : beq x y = true) : x.eval = y.eval := by
  simp only [beq, Bool.and_eq_true, SZ.beq_iff] at h
  obtain ⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩ := h
  simp only [eval, h0, h1, h2, h3, h4, h5]

private theorem bar_identity (a0 a1 a2 a3 a4 a5 : ℂ) :
    (a0 - a3) + (-a2) * U + (-a1) * U ^ 2 + (-a3) * U ^ 3 + (a5 - a2) * U ^ 4 +
      (a4 - a1) * U ^ 5 =
    a0 + a1 * (-U ^ 2 - U ^ 5) + a2 * (-U ^ 2 - U ^ 5) ^ 2 + a3 * (-U ^ 2 - U ^ 5) ^ 3 +
      a4 * (-U ^ 2 - U ^ 5) ^ 4 + a5 * (-U ^ 2 - U ^ 5) ^ 5 := by
  linear_combination ((-1) * a3 + (-1) * a2 * U + ((-1) * a2 + a5) * U ^ 4 + a4 * U ^ 5 +
    2 * a3 * U ^ 6 + (-1) * a5 * U ^ 7 + (-2) * a4 * U ^ 8 + a3 * U ^ 9 + a5 * U ^ 10 +
    (-3) * a4 * U ^ 11 + 5 * a5 * U ^ 13 + (-1) * a4 * U ^ 14 + 4 * a5 * U ^ 16 +
    a5 * U ^ 19) * U_cyc

@[simp] theorem eval_bar (x : Z6) : (bar x).eval = (starRingEnd ℂ) x.eval := by
  have h := bar_identity x.c0.val x.c1.val x.c2.val x.c3.val x.c4.val x.c5.val
  simp only [bar, eval, SZ.val_sub, SZ.val_neg, map_add, map_mul, map_pow, map_intCast,
    conj_U]
  push_cast
  linear_combination h

/-! ### Real parts -/

/-- `u = 2 cos (2π/9)`. -/
noncomputable def u : ℝ := 2 * Real.cos (2 * Real.pi / 9)

theorem U_re : U.re = Real.cos (2 * Real.pi / 9) := by
  rw [U, Hepta.root, Hepta.cis, Hepta.step, Complex.exp_ofReal_mul_I_re]
  norm_num

theorem u_eq : ((u : ℝ) : ℂ) = U + (-U ^ 2 - U ^ 5) := by
  rw [← conj_U, Complex.add_conj, U_re, u]

theorem u_cubic : u ^ 3 - 3 * u + 1 = 0 := by
  have h : (((u ^ 3 - 3 * u + 1 : ℝ)) : ℂ) = 0 := by
    push_cast
    rw [u_eq]
    linear_combination (1 + (-3) * U + 3 * U ^ 2 + 3 * U ^ 5 + (-2) * U ^ 6 +
      (-1) * U ^ 9) * U_cyc
  exact_mod_cast h

theorem one_lt_u : 1 < u := by
  have h : Real.cos (Real.pi / 3) < Real.cos (2 * Real.pi / 9) := by
    apply Real.cos_lt_cos_of_nonneg_of_le_pi
    · positivity
    · linarith [Real.pi_pos]
    · linarith [Real.pi_pos]
  rw [Real.cos_pi_div_three] at h
  rw [u]; linarith

/-- The three integer coefficients of `2 Re x` in the basis `1, u, u^2`. -/
@[inline] def reA (x : Z6) : SZ :=
  ((((x.c0.add x.c0).sub (x.c2.add x.c2)).sub x.c3).add (x.c4.add x.c5)).add (x.c4.add x.c5)
@[inline] def reB (x : Z6) : SZ := (x.c1.sub x.c4).sub x.c5
@[inline] def reC (x : Z6) : SZ := (x.c2.sub x.c4).sub x.c5

private theorem re_identity (a0 a1 a2 a3 a4 a5 : ℂ) :
    (a0 + a1 * U + a2 * U ^ 2 + a3 * U ^ 3 + a4 * U ^ 4 + a5 * U ^ 5) +
      (a0 + a1 * (-U ^ 2 - U ^ 5) + a2 * (-U ^ 2 - U ^ 5) ^ 2 + a3 * (-U ^ 2 - U ^ 5) ^ 3 +
        a4 * (-U ^ 2 - U ^ 5) ^ 4 + a5 * (-U ^ 2 - U ^ 5) ^ 5) =
    (2 * a0 - 2 * a2 - a3 + 2 * a4 + 2 * a5) + (a1 - a4 - a5) * (U + (-U ^ 2 - U ^ 5)) +
      (a2 - a4 - a5) * (U + (-U ^ 2 - U ^ 5)) ^ 2 := by
  linear_combination ((a3 + 2 * a2 - 2 * a4 - 2 * a5) + (a4 + a5) * U + a4 * U ^ 4 +
    (-1) * a4 * U ^ 5 + (-2) * a3 * U ^ 6 + a5 * U ^ 7 + 2 * a4 * U ^ 8 + (-1) * a3 * U ^ 9 +
    (-1) * a5 * U ^ 10 + 3 * a4 * U ^ 11 + (-5) * a5 * U ^ 13 + a4 * U ^ 14 +
    (-4) * a5 * U ^ 16 + (-1) * a5 * U ^ 19) * U_cyc

theorem two_re (x : Z6) :
    2 * x.eval.re = (reA x).val + (reB x).val * u + (reC x).val * u ^ 2 := by
  have h := re_identity x.c0.val x.c1.val x.c2.val x.c3.val x.c4.val x.c5.val
  have hc : x.eval + (starRingEnd ℂ) x.eval = ((2 * x.eval.re : ℝ) : ℂ) := by
    rw [Complex.add_conj]
  have hb := eval_bar x
  simp only [bar, eval, SZ.val_sub, SZ.val_neg] at hb
  apply Complex.ofReal_injective
  rw [← hc]
  simp only [eval, map_add, map_mul, map_pow, map_intCast, conj_U]
  simp only [reA, reB, reC, SZ.val_add, SZ.val_sub]
  push_cast
  rw [u_eq]
  linear_combination h

/-! ### Sign tests -/

/-- Precision. -/
def bigQ : Nat := 10000000000000000000000000000000000000000
/-- `bigL / bigQ < u < (bigL + 1) / bigQ`. -/
def bigL : Nat := 15320888862379560704047853011108333478716

private theorem cubic_zero : (u * bigQ) ^ 3 - 3 * (u * bigQ) * (bigQ : ℝ) ^ 2 + (bigQ : ℝ) ^ 3 = 0 := by
  have e : (u * bigQ) ^ 3 - 3 * (u * bigQ) * (bigQ : ℝ) ^ 2 + (bigQ : ℝ) ^ 3 =
      (bigQ : ℝ) ^ 3 * (u ^ 3 - 3 * u + 1) := by ring
  rw [e, u_cubic, mul_zero]

theorem bracket_low : (bigL : ℝ) < u * bigQ := by
  have hQ : (0 : ℝ) < bigQ := by norm_num [bigQ]
  have h1 := one_lt_u
  have hL : (bigL : ℝ) ^ 3 - 3 * bigL * (bigQ : ℝ) ^ 2 + (bigQ : ℝ) ^ 3 < 0 := by
    norm_num [bigL, bigQ]
  by_contra hn
  push Not at hn
  set t := u * (bigQ : ℝ) with ht
  have htQ : (bigQ : ℝ) ≤ t := by rw [ht]; nlinarith
  have key : ((bigL : ℝ) ^ 3 - 3 * bigL * (bigQ : ℝ) ^ 2 + (bigQ : ℝ) ^ 3) -
      (t ^ 3 - 3 * t * (bigQ : ℝ) ^ 2 + (bigQ : ℝ) ^ 3) =
      ((bigL : ℝ) - t) * ((bigL : ℝ) ^ 2 + bigL * t + t ^ 2 - 3 * (bigQ : ℝ) ^ 2) := by ring
  have h2 : 0 ≤ (bigL : ℝ) ^ 2 + bigL * t + t ^ 2 - 3 * (bigQ : ℝ) ^ 2 := by
    nlinarith [mul_le_mul htQ htQ hQ.le (le_trans hQ.le htQ),
      mul_le_mul (le_trans htQ hn) htQ hQ.le (by positivity : (0:ℝ) ≤ bigL)]
  have h3 : 0 ≤ ((bigL : ℝ) - t) * ((bigL : ℝ) ^ 2 + bigL * t + t ^ 2 - 3 * (bigQ : ℝ) ^ 2) :=
    mul_nonneg (sub_nonneg.mpr hn) h2
  have h4 := cubic_zero
  rw [← ht] at h4
  linarith

theorem bracket_high : u * bigQ < bigL + 1 := by
  have hQ : (0 : ℝ) < bigQ := by norm_num [bigQ]
  have h1 := one_lt_u
  have hL : (0 : ℝ) < ((bigL : ℝ) + 1) ^ 3 - 3 * ((bigL : ℝ) + 1) * (bigQ : ℝ) ^ 2 + (bigQ : ℝ) ^ 3 := by
    norm_num [bigL, bigQ]
  have hq1 : (bigQ : ℝ) ≤ (bigL : ℝ) + 1 := by norm_num [bigL, bigQ]
  by_contra hn
  push Not at hn
  set t := u * (bigQ : ℝ) with ht
  set M : ℝ := (bigL : ℝ) + 1 with hM
  have key : (t ^ 3 - 3 * t * (bigQ : ℝ) ^ 2 + (bigQ : ℝ) ^ 3) -
      (M ^ 3 - 3 * M * (bigQ : ℝ) ^ 2 + (bigQ : ℝ) ^ 3) =
      (t - M) * (t ^ 2 + t * M + M ^ 2 - 3 * (bigQ : ℝ) ^ 2) := by ring
  have h2 : 0 ≤ t ^ 2 + t * M + M ^ 2 - 3 * (bigQ : ℝ) ^ 2 := by
    nlinarith [mul_le_mul hq1 hq1 hQ.le (le_trans hQ.le hq1),
      mul_le_mul (le_trans hq1 hn) hq1 hQ.le (le_trans hQ.le (le_trans hq1 hn)),
      mul_le_mul (le_trans hq1 hn) (le_trans hq1 hn) hQ.le (le_trans hQ.le (le_trans hq1 hn))]
  have h3 : 0 ≤ (t - M) * (t ^ 2 + t * M + M ^ 2 - 3 * (bigQ : ℝ) ^ 2) :=
    mul_nonneg (sub_nonneg.mpr hn) h2
  have h4 := cubic_zero
  rw [← ht] at h4
  linarith

/-- `Q^2`, `L Q`, `L^2` and `2 L + 1`. -/
def kQQ : Nat := bigQ * bigQ
def kLQ : Nat := bigL * bigQ
def kLL : Nat := bigL * bigL
def kE : Nat := 2 * bigL + 1

/-- The rounded value `A Q^2 + B L Q + C L^2`. -/
@[inline] def tval (x : Z6) : SZ :=
  (((reA x).smul kQQ).add ((reB x).smul kLQ)).add ((reC x).smul kLL)
/-- The rounding error bound `|B| Q + |C| (2L+1)`. -/
@[inline] def terr (x : Z6) : Nat :=
  Nat.add (Nat.mul (reB x).natAbs bigQ) (Nat.mul (reC x).natAbs kE)

/-- Certifies `0 < Re x`. -/
@[inline] def posTest (x : Z6) : Bool :=
  let t := tval x
  Nat.blt (Nat.add t.n (terr x)) t.p
/-- Certifies `Re x < 0`. -/
@[inline] def negTest (x : Z6) : Bool :=
  let t := tval x
  Nat.blt (Nat.add t.p (terr x)) t.n
/-- Certifies `Re x = 0` from vanishing coefficients. -/
@[inline] def zeroTest (x : Z6) : Bool :=
  (reA x).isZero && (reB x).isZero && (reC x).isZero
/-- Certifies `0 ≤ Re x`. -/
@[inline] def nonnegTest (x : Z6) : Bool := zeroTest x || posTest x
/-- Certifies `Re x ≤ 0`. -/
@[inline] def nonposTest (x : Z6) : Bool := zeroTest x || negTest x

private theorem error_bound (A B C u L Q : ℝ) (hQ : 0 < Q) (h1 : L < u * Q)
    (h2 : u * Q < L + 1) (hL : 0 ≤ L) :
    |Q ^ 2 * (A + B * u + C * u ^ 2) - (A * Q ^ 2 + B * (L * Q) + C * (L * L))| ≤
      |B| * Q + |C| * (2 * L + 1) := by
  have e : Q ^ 2 * (A + B * u + C * u ^ 2) - (A * Q ^ 2 + B * (L * Q) + C * (L * L)) =
      B * Q * (u * Q - L) + C * ((u * Q - L) * (u * Q + L)) := by ring
  rw [e]
  have hd0 : 0 < u * Q - L := by linarith
  have hd1 : u * Q - L < 1 := by linarith
  have hs0 : 0 < u * Q + L := by linarith
  have hs1 : u * Q + L < 2 * L + 1 := by linarith
  calc |B * Q * (u * Q - L) + C * ((u * Q - L) * (u * Q + L))|
      ≤ |B * Q * (u * Q - L)| + |C * ((u * Q - L) * (u * Q + L))| := abs_add_le _ _
    _ ≤ |B| * Q + |C| * (2 * L + 1) := by
      apply add_le_add
      · rw [abs_mul, abs_mul, abs_of_pos hQ, abs_of_pos hd0]
        exact mul_le_of_le_one_right (mul_nonneg (abs_nonneg B) hQ.le) hd1.le
      · rw [abs_mul, abs_mul, abs_of_pos hd0, abs_of_pos hs0]
        have hp : (u * Q - L) * (u * Q + L) ≤ 2 * L + 1 := by
          calc (u * Q - L) * (u * Q + L) ≤ 1 * (u * Q + L) :=
                mul_le_mul_of_nonneg_right hd1.le hs0.le
            _ ≤ 2 * L + 1 := by linarith
        exact mul_le_mul_of_nonneg_left hp (abs_nonneg C)

private theorem tval_close (x : Z6) :
    |(bigQ : ℝ) ^ 2 * (2 * x.eval.re) - ((tval x).val : ℝ)| ≤ (terr x : ℝ) := by
  have h := error_bound (reA x).val (reB x).val (reC x).val u bigL bigQ
    (by norm_num [bigQ]) bracket_low (by linarith [bracket_high]) (by positivity)
  rw [two_re]
  have ht : ((tval x).val : ℝ) = (reA x).val * (bigQ : ℝ) ^ 2 + (reB x).val * ((bigL : ℝ) * bigQ) +
      (reC x).val * ((bigL : ℝ) * bigL) := by
    simp only [tval, SZ.val_add, SZ.val_smul, kQQ, kLQ, kLL]; push_cast; ring
  have he : (terr x : ℝ) = |((reB x).val : ℝ)| * bigQ + |((reC x).val : ℝ)| * (2 * bigL + 1) := by
    simp only [terr, kE, Nat.add_eq, Nat.mul_eq]; push_cast
    rw [← Int.cast_abs, ← Int.cast_abs, ← SZ.natAbs_eq, ← SZ.natAbs_eq]
    push_cast; ring
  rw [ht, he]
  exact h

theorem re_pos {x : Z6} (h : posTest x = true) : 0 < x.eval.re := by
  have hc := tval_close x
  simp only [posTest, Nat.blt_eq, Nat.add_eq] at h
  have h' : ((tval x).n : ℝ) + terr x < (tval x).p := by exact_mod_cast h
  have hv : ((tval x).val : ℝ) = (tval x).p - (tval x).n := by simp [SZ.val]
  have hQ : (0 : ℝ) < (bigQ : ℝ) ^ 2 := by norm_num [bigQ]
  have := (abs_le.mp hc).1
  by_contra hn
  push Not at hn
  nlinarith

theorem re_neg {x : Z6} (h : negTest x = true) : x.eval.re < 0 := by
  have hc := tval_close x
  simp only [negTest, Nat.blt_eq, Nat.add_eq] at h
  have h' : ((tval x).p : ℝ) + terr x < (tval x).n := by exact_mod_cast h
  have hv : ((tval x).val : ℝ) = (tval x).p - (tval x).n := by simp [SZ.val]
  have hQ : (0 : ℝ) < (bigQ : ℝ) ^ 2 := by norm_num [bigQ]
  have := (abs_le.mp hc).2
  by_contra hn
  push Not at hn
  nlinarith

theorem re_zero {x : Z6} (h : zeroTest x = true) : x.eval.re = 0 := by
  simp only [zeroTest, Bool.and_eq_true, SZ.isZero_iff] at h
  obtain ⟨⟨ha, hb⟩, hc⟩ := h
  have := two_re x
  rw [ha, hb, hc] at this
  push_cast at this
  linarith

theorem re_nonneg {x : Z6} (h : nonnegTest x = true) : 0 ≤ x.eval.re := by
  rcases Bool.or_eq_true_iff.mp h with h | h
  · exact (re_zero h).ge
  · exact (re_pos h).le

theorem re_nonpos {x : Z6} (h : nonposTest x = true) : x.eval.re ≤ 0 := by
  rcases Bool.or_eq_true_iff.mp h with h | h
  · exact (re_zero h).le
  · exact (re_neg h).le

end Z6
end Existence.Nine
