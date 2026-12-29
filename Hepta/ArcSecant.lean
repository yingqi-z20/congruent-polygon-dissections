module
public import Hepta.ArcUnit

@[expose] public section
noncomputable section
namespace Hepta.Arc
open Complex
open scoped ComplexConjugate

open Q42 Petal
variable {ρ : ℂ}


theorem chord_powers {x y : ℂ} (hx : ‖x‖=1) (hy : ‖y‖=1) (j : ℕ) :
    ‖x^j-y^j‖ ≤ j*‖x-y‖ := by
  induction j with
  | zero => simp
  | succ j ih =>
    have he : x^(j+1)-y^(j+1) = (x^j-y^j)*x + y^j*(x-y) := by ring
    rw [he]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,norm_mul,norm_pow,hx,hy,one_pow,one_mul,mul_one,Nat.cast_succ,add_mul,one_mul]
    exact add_le_add_left ih _

variable (h : Compass ρ)
include h

theorem mixed_cross (a b p : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1) (j : ℕ) :
    ‖((p*(1-p):ℝ):ℂ)*(unit ρ b^j-unit ρ a^j)*(unit ρ b-unit ρ a)‖ ≤
      3 * j * (b-a)^2 := by
  have h1 : 0 ≤ 1-p := sub_nonneg.mpr hp'
  rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg hp h1)]
  have hu : p*(1-p) ≤ 1/4 := by nlinarith [sq_nonneg (p-1/2)]
  have he := (chord_powers (unit_one h b) (unit_one h a) j).trans
    (mul_le_mul_of_nonneg_left (step_bound h a b) (Nat.cast_nonneg j))
  refine (mul_le_mul (mul_le_mul hu he (norm_nonneg _) (by norm_num))
    (step_bound h a b) (norm_nonneg _) (by positivity)).trans_eq ?_
  have hs := axisNorm h
  linear_combination j * |b-a|^2 * hs + (3:ℝ)*j * sq_abs (b-a)

theorem uniform_secant (a b p : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1) (j : ℕ) :
    ‖unit ρ ((1-p)*a+p*b)^j - mix p (unit ρ a^j) (unit ρ b^j)‖ ≤
      (3/2)*(b-a)^2*j^2 := by
  let z := unit ρ ((1-p)*a+p*b)
  let x := unit ρ a
  let y := unit ρ b
  change ‖z^j - mix p (x^j) (y^j)‖ ≤ _
  induction j with
  | zero => simp [mix]
  | succ j ih =>
    have hm : ‖mix p (x^j) (y^j)‖ ≤ 1 := by
      apply (norm_add_le _ _).trans
      rw [norm_mul,norm_mul,norm_pow,norm_pow,show ‖x‖=1 from unit_one h a,
        show ‖y‖=1 from unit_one h b,one_pow,mul_one,mul_one,
        ← ofReal_one,← ofReal_sub,Complex.norm_real,Complex.norm_real,
        Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg hp,abs_of_nonneg (sub_nonneg.mpr hp')]
      linarith
    have he : z^(j+1)-mix p (x^(j+1)) (y^(j+1)) =
        (z^j-mix p (x^j) (y^j))*z + mix p (x^j) (y^j)*(z-mix p x y)
        - ((p*(1-p):ℝ):ℂ)*(y^j-x^j)*(y-x) := by
      unfold mix
      push_cast
      ring
    rw [he]
    refine (norm_sub_le _ _).trans ((add_le_add (norm_add_le _ _) (mixed_cross h a b p hp hp' j)).trans ?_)
    rw [norm_mul,norm_mul,show ‖z‖=1 from unit_one h _,mul_one,Nat.cast_succ]
    have hh := mul_le_mul hm (unit_secant h a b p hp hp') (norm_nonneg _) zero_le_one
    exact (add_le_add_left (add_le_add ih hh) _).trans_eq (by ring)

theorem signed_secant (a b p : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1) (j : ℤ) :
    ‖unit ρ ((1-p)*a+p*b)^j - mix p (unit ρ a^j) (unit ρ b^j)‖ ≤
      (3/2)*(b-a)^2*(j:ℝ)^2 := by
  cases j with
  | ofNat j => simpa using uniform_secant h a b p hp hp' j
  | negSucc j =>
    have inv (x : ℝ) : unit ρ x ^ Int.negSucc j = conj (unit ρ x ^ (j+1)) := by
      rw [zpow_negSucc,inv_eq_conj (by rw [norm_pow,unit_one h,one_pow])]
    have hm (x y : ℂ) : mix p (conj x) (conj y) = conj (mix p x y) := by simp [mix]
    rw [inv,inv,inv,hm,← map_sub,norm_conj,Int.cast_negSucc,neg_sq]
    simpa using uniform_secant h a b p hp hp' (j+1)

end Hepta.Arc

