module
public import Hepta.Equation
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle

@[expose] public section
noncomputable section
namespace Hepta
open Set Complex Real

/-! Rational additive characters of the circle separate rotations of
infinite order. Only one such character at a time will be needed. -/
structure Rate where
  val : Circle → ℚ
  mul' : ∀ x y, val (x*y) = val x + val y

instance : CoeFun Rate (fun _ => Circle → ℚ) := ⟨Rate.val⟩

namespace Rate

variable (d : Rate)

@[simp] theorem mul (x y : Circle) : d (x*y) = d x + d y := d.mul' _ _

@[simp] theorem one : d 1 = 0 := by
  have h := d.mul 1 1
  rw [one_mul] at h
  linarith

@[simp] theorem inv (x : Circle) : d x⁻¹ = -d x := by
  apply eq_neg_of_add_eq_zero_left
  rw [← d.mul,inv_mul_cancel,d.one]

@[simp] theorem div (x y : Circle) : d (x/y) = d x - d y := by
  rw [div_eq_mul_inv,d.mul,d.inv,sub_eq_add_neg]

@[simp] theorem pow (x : Circle) (n : ℕ) : d (x^n) = n * d x := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ,d.mul,ih,Nat.cast_succ,add_mul,one_mul]

theorem torsion {x : Circle} {n : ℕ} (hn : 0 < n) (h : x ^ n = 1) : d x = 0 := by
  have e := congrArg d.val h
  rw [d.pow,d.one] at e
  exact (mul_eq_zero.mp e).resolve_left (Nat.cast_ne_zero.mpr hn.ne')

@[simp] theorem negOne : d (-1) = 0 := d.torsion (n := 2) (by decide) (by simp)
@[simp] theorem neg (x : Circle) : d (-x) = d x := by
  rw [← neg_one_mul x,d.mul,d.negOne,zero_add]

theorem detect {x : Circle} (h : ¬IsOfFinOrder x) : ∃ d : Rate, d x ≠ 0 := by
  let V := Submodule.span ℚ ({2*π} : Set ℝ)
  have hn : V.mkQ (arg x) ≠ 0 := by
    intro hz
    obtain ⟨q,hq⟩ := Submodule.mem_span_singleton.mp ((Submodule.Quotient.mk_eq_zero V).mp hz)
    apply h
    apply isOfFinOrder_iff_pow_eq_one.mpr
    refine ⟨q.den,q.den_pos,?_⟩
    have hs : q.den • arg x = q.num • (2*π) := by
      rw [← hq,← Nat.cast_smul_eq_nsmul ℚ,← smul_assoc,smul_eq_mul,Rat.den_mul_eq_num,
        Int.cast_smul_eq_zsmul]
    rw [← Circle.exp_arg x,← Circle.exp_nsmul,hs,zsmul_eq_mul,Circle.exp_int_mul_two_pi]
  obtain ⟨f,hf⟩ := Module.Projective.exists_dual_ne_zero ℚ hn
  let L := f.comp V.mkQ
  have hp : L (2*π) = 0 := by
    have hV : V.mkQ (2*π) = 0 := (Submodule.Quotient.mk_eq_zero V).mpr
      (Submodule.subset_span (Set.mem_singleton _))
    simp [L,hV]
  have he (a b : Circle) : L (arg (a*b : Circle)) = L (arg a) + L (arg b) := by
    have e : Circle.exp (arg (a*b : Circle)) = Circle.exp (arg a + arg b) := by
      rw [Circle.exp_add,Circle.exp_arg,Circle.exp_arg,Circle.exp_arg]
    obtain ⟨n,hh⟩ := Circle.exp_eq_exp.mp e
    rw [hh,← zsmul_eq_mul,map_add,map_add,map_zsmul,hp,smul_zero,add_zero]
  exact ⟨⟨fun z => L (arg z),he⟩,hf⟩

theorem finite_iff {x : Circle} : IsOfFinOrder x ↔ ∀ d : Rate, d x = 0 := by
  constructor
  · intro h d
    obtain ⟨n,hn,he⟩ := h.exists_pow_eq_one
    exact d.torsion hn he
  · intro h
    by_contra hn
    obtain ⟨d,hd⟩ := detect hn
    exact hd (h d)

end Rate
end Hepta
