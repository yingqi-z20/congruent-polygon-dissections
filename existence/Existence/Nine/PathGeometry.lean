module

public import Existence.Nine.Defs

/-! A two-axis reduction for the central disk in the nonagon graph.
The directions of two steps differ by 120 degrees. If a displacement has
m and n remaining signed steps, its length is at least (m+n) times half
the mesh. Averaging the squared radii after taking one of these steps
shows that some order of the steps stays inside the disk. -/

@[expose] public section
noncomputable section

namespace Existence.Nine.Paths
open Rounding Complex
open scoped RealInnerProductSpace

def turn (a : Γ) (j : ℕ) : Γ :=
  ⟨U^j * a, Existence.mul_mem (by decide) U_prim a.property j⟩

@[simp] theorem turn_norm (a : Γ) (j : ℕ) : ‖(turn a j : ℂ)‖ = ‖(a:ℂ)‖ := by
  change ‖U^j * (a:ℂ)‖ = _
  rw [norm_mul, norm_pow, norm_U, one_pow, one_mul]

@[simp] theorem turn_zero (a : Γ) : turn a 0 = a :=
  Subtype.ext (by change U^0 * (a:ℂ) = _; rw [pow_zero,one_mul])

private theorem omega_im_ne : (U^3).im ≠ 0 := by
  intro he
  apply U_prim.pow_ne_one_of_pos_of_lt (l := 6) (by decide) (by decide)
  calc
    U ^ 6 = (starRingEnd ℂ) (U^3) * U^3 := by rw [conj_eq_iff_im.mpr he, ← pow_add]
    _ = 1 := conj_U_pow 3

theorem basis_li {a : Γ} (ha : 0 < ‖(a:ℂ)‖) :
    LinearIndependent ℝ ![(a:ℂ),(turn a 3:ℂ)] := by
  have hn := norm_pos_iff.mp ha
  refine linearIndependent_fin2.mpr ⟨mul_ne_zero (pow_ne_zero _ U_ne_zero) hn, ?_⟩
  intro r h
  change r • (U^3 * (a:ℂ)) = (a:ℂ) at h
  rw [real_smul, ← mul_assoc] at h
  have he : (r:ℂ) * U^3 = 1 := mul_right_cancel₀ hn (h.trans (one_mul _).symm)
  have hi := congrArg Complex.im he
  simp only [mul_im, ofReal_re, ofReal_im, zero_mul, add_zero, one_im] at hi
  obtain rfl := (mul_eq_zero.mp hi).resolve_right omega_im_ne
  simp at he

/-- Rounding in a lattice basis uses at most two mesh lengths. -/
private theorem round_error (r : ℝ) (a : ℂ) :
    ‖(r:ℂ) * a - (⌊r⌋:ℤ) • a‖ ≤ ‖a‖ := by
  rw [zsmul_eq_mul, ← sub_mul, ← ofReal_intCast, ← ofReal_sub, norm_mul,
    norm_real, Real.norm_eq_abs]
  change |Int.fract r| * ‖a‖ ≤ ‖a‖
  rw [abs_of_nonneg (Int.fract_nonneg r)]
  exact mul_le_of_le_one_left (norm_nonneg _) (Int.fract_lt_one r).le

theorem reduce {a : Γ} (ha : 0 < ‖(a:ℂ)‖) (z : ℂ) :
    ∃ m n : ℤ, ‖z + ((m • a + n • turn a 3 : Γ) : ℂ)‖ ≤ 2*‖(a:ℂ)‖ := by
  let w := z / (a:ℂ)
  let t := w.im / (U^3).im
  let r := w.re - t * (U^3).re
  have he : w = (r:ℂ) + (t:ℂ) * U^3 := by
    apply Complex.ext
    · simp [r]
    · simp [t, div_mul_cancel₀ _ omega_im_ne]
  have hz : z = (r:ℂ) * (a:ℂ) + (t:ℂ) * (turn a 3:ℂ) := by
    unfold w at he
    rw [div_eq_iff (norm_pos_iff.mp ha), add_mul, mul_assoc] at he
    exact he
  refine ⟨-⌊r⌋,-⌊t⌋,?_⟩
  rw [hz,neg_smul,neg_smul, ← neg_add, AddSubgroup.coe_neg, AddSubgroup.coe_add,
    AddSubgroup.coe_zsmul, AddSubgroup.coe_zsmul, ← sub_eq_add_neg, add_sub_add_comm]
  apply (norm_add_le _ _).trans
  exact (add_le_add (round_error r (a:ℂ)) (round_error t (turn a 3:ℂ))).trans_eq
    (by rw [turn_norm, two_mul])

def Axis (a p : Γ) (j : ℕ) : Prop := p = turn a j ∨ p = -turn a j

variable {a p q : Γ}

theorem Axis.norm {j : ℕ} (h : Axis a p j) : ‖(p:ℂ)‖ = ‖(a:ℂ)‖ := by
  rcases h with rfl|rfl <;> simp

private theorem angle (a : Γ) :
    2 * inner ℝ (a:ℂ) (turn a 3:ℂ) = -‖(a:ℂ)‖ ^ 2 := by
  have h : (a:ℂ) + (turn a 3:ℂ) = -(turn a 6:ℂ) := by
    change (a:ℂ) + U^3 * (a:ℂ) = -(U^6 * (a:ℂ))
    linear_combination (a:ℂ) * U_cyc
  have hn := norm_add_sq_real (a:ℂ) (turn a 3:ℂ)
  rw [h, norm_neg, turn_norm, turn_norm] at hn
  linarith

private theorem angle_ge (hp : Axis a p 0) (hq : Axis a q 3) :
    -‖(a:ℂ)‖ ^ 2 ≤ 2 * inner ℝ (p:ℂ) (q:ℂ) := by
  have h := angle a
  rcases hp with rfl|rfl <;> rcases hq with rfl|rfl <;>
    simp only [turn_zero,AddSubgroup.coe_neg,inner_neg_left,inner_neg_right] <;>
    nlinarith [sq_nonneg ‖(a:ℂ)‖]

private theorem nsmul_re (m : ℕ) (p : ℂ) : m • p = (m:ℝ) • p :=
  (Nat.cast_smul_eq_nsmul ℝ m p).symm

theorem separation (hp : Axis a p 0) (hq : Axis a q 3) (m n : ℕ) :
    (((m:ℝ)+n) * ‖(a:ℂ)‖)^2 ≤ 4 * ‖m • (p:ℂ) + n • (q:ℂ)‖^2 := by
  rw [nsmul_re, nsmul_re, norm_add_sq_real, real_inner_smul_left, real_inner_smul_right,
      norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (Nat.cast_nonneg _), hp.norm, hq.norm]
  have h := mul_le_mul_of_nonneg_left (angle_ge hp hq) (show 0 ≤ (m:ℝ) * n by positivity)
  linarith only [h,sq_nonneg (((m:ℝ)-n) * ‖(a:ℂ)‖)]

theorem bound_steps {a : Γ} (ha : 0 < ‖(a:ℂ)‖) :
    ∃ K : ℕ, ∀ {p q : Γ}, Axis a p 0 → Axis a q 3 → ∀ (m n : ℕ),
      ‖m • (p:ℂ) + n • (q:ℂ)‖ ≤ 3/10 → m + n ≤ K := by
  obtain ⟨K,hK⟩ := exists_nat_gt (1 / ‖(a:ℂ)‖)
  refine ⟨K,?_⟩
  intro p q hp hq m n h
  have h1 := separation hp hq m n
  have h2 : ((m:ℝ) + n) * ‖(a:ℂ)‖ ≤ 1 := by
    nlinarith only [h1,pow_le_pow_left₀ (norm_nonneg _) h 2,
      sq_nonneg (((m:ℝ)+n) * ‖(a:ℂ)‖ - 1)]
  have h3 := (le_div_iff₀ ha).mpr h2
  exact_mod_cast (h3.trans hK.le)

/-- A remaining shortest coordinate move can always stay inside the disk,
provided that the desired endpoint lies in the smaller disk. -/
theorem next_step (hp : Axis a p 0) (hq : Axis a q 3) (ha : ‖(a:ℂ)‖ ≤ 1 / 20)
    {x : ℂ} (hx : ‖x‖ ≤ 3/20) {m n : ℕ} (hmn : 0 < m+n)
    (hy : ‖x + (m • (p:ℂ) + n • (q:ℂ))‖ ≤ 2*‖(a:ℂ)‖) :
    0 < m ∧ ‖x + (p:ℂ)‖ ≤ 3/20 ∨ 0 < n ∧ ‖x + (q:ℂ)‖ ≤ 3/20 := by
  have h0 : 0 ≤ (m:ℝ) + n - 1 := sub_nonneg.mpr (by exact_mod_cast hmn)
  have hx' := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hx 2) h0
  have hy' := pow_le_pow_left₀ (norm_nonneg _) hy 2
  have hm := separation hp hq m n
  have hid := norm_add_sq_real x (m • (p:ℂ) + n • (q:ℂ))
  rw [inner_add_right, nsmul_re m (p:ℂ), nsmul_re n (q:ℂ), real_inner_smul_right,
    real_inner_smul_right, ← nsmul_re, ← nsmul_re] at hid
  by_contra! h
  have bad (k : ℕ) (u : ℂ) (hb : 0 < k → 3/20 < ‖x+u‖) :
      (k:ℝ) * (3/20)^2 ≤ k * ‖x+u‖^2 := by
    by_cases hk : k = 0
    · simp [hk]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num)
      (hb (Nat.pos_of_ne_zero hk)).le 2) (Nat.cast_nonneg _)
  have hp' := bad m (p:ℂ) h.1
  have hq' := bad n (q:ℂ) h.2
  rw [norm_add_sq_real,hp.norm] at hp'
  rw [norm_add_sq_real,hq.norm] at hq'
  linarith only [hx', hy', hm, hid, hp', hq', pow_le_pow_left₀ (norm_nonneg _) ha 2,
    sq_nonneg (((m:ℝ)+n-2)*‖(a:ℂ)‖)]

end Existence.Nine.Paths
