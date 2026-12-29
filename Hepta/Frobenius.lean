module

public import Hepta.Equation
public import Mathlib.Algebra.CharP.Lemmas
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Dual.Lemmas

@[expose] public section
noncomputable section
namespace Hepta.Rot
open Finset Function

/-! A short replacement for the character argument in the direct case.
For commuting shifts, the sevenfold iterate modulo 7 is the sum of the
seventh powers. A shortest integral kernel vector is annihilated by both
operators, because the latter has only five summands. -/

variable {u : Fin 5 → Circle}

def Null {R : Type*} [AddCommMonoid R] (u : Fin 5 → Circle) (f : Circle → R) :=
  ∀ y, ∑ i, f (y * u i) = 0

theorem integral_kernel {f : Circle → ℂ} {O : Prop}
    (hf : HasFiniteSupport f) (hn : f ≠ 0) (he : Null u f)
    (ho : O → ∀ y, f (-y) = - f y) :
    ∃ g : Circle → ℤ, HasFiniteSupport g ∧ g ≠ 0 ∧ Null u g ∧
      (O → ∀ y, g (-y) = -g y) := by
  classical
  obtain ⟨x,hx⟩ := Function.ne_iff.mp hn
  obtain ⟨L,hx'⟩ := Module.Projective.exists_dual_ne_zero ℚ (show f x ≠ 0 from hx)
  let d := fun y => (L (f y)).den
  let D := ∏ y ∈ hf.toFinset, d y
  have hD : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr
    (prod_ne_zero_iff.mpr fun y _ => Rat.den_ne_zero _)
  have hg (y : Circle) : ∃ a : ℤ, (a : ℚ) = D * L (f y) := by
    by_cases h : f y = 0
    · exact ⟨0,by simp [h]⟩
    obtain ⟨b,hb⟩ : d y ∣ D := dvd_prod_of_mem d (hf.mem_toFinset.mpr h)
    refine ⟨b * (L (f y)).num,?_⟩
    rw [hb,Int.cast_mul,Int.cast_natCast,Nat.cast_mul,mul_comm (d y : ℚ),mul_assoc,
        show (d y : ℚ) * L (f y) = ((L (f y)).num : ℚ) from Rat.den_mul_eq_num _]
  choose g hg using hg
  refine ⟨g,hf.subset ?_,?_,?_,?_⟩
  · intro y hy
    change f y ≠ 0
    intro h
    exact hy (Int.cast_injective (α := ℚ) (by simp [hg,h]))
  · intro h
    have hn : (g x : ℚ) ≠ 0 := (hg x).trans_ne (mul_ne_zero hD hx')
    exact hn (by simp [h])
  · intro y
    apply Int.cast_injective (α := ℚ)
    rw [Int.cast_sum,Int.cast_zero]
    simp_rw [hg, ← mul_sum, ← map_sum, he y, map_zero,mul_zero]
  · intro h y
    apply Int.cast_injective (α := ℚ)
    rw [Int.cast_neg,hg,hg,ho h,map_neg,mul_neg]

open MonoidAlgebra in
theorem mod_seven {g : Circle → ℤ} (hf : HasFiniteSupport g) (he : Null u g) (y : Circle) :
    (7 : ℤ) ∣ ∑ i, g (y * (u i)^7) := by
  classical
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  let : CharP (MonoidAlgebra (ZMod 7) Circle) 7 :=
    (CharP.charP_iff_prime_eq_zero (by decide : Nat.Prime 7)).mpr (by
      rw [← map_natCast (singleOneRingHom : ZMod 7 →+* MonoidAlgebra (ZMod 7) Circle),
          CharP.cast_eq_zero (ZMod 7) 7, map_zero])
  let P := fun v : Fin 5 → Circle => ∑ i, single (v i)⁻¹ (1 : ZMod 7)
  let G : MonoidAlgebra (ZMod 7) Circle := ofCoeff (Finsupp.ofSupportFinite
    (fun z => (g z : ZMod 7)) (hf.comp (g := fun a : ℤ => (a : ZMod 7)) (by simp)))
  have hc (v : Fin 5 → Circle) (z) :
      (P v * G).coeff z = ((∑ i, g (z * v i) : ℤ) : ZMod 7) := by
    have hG (w) : G.coeff w = (g w : ZMod 7) := rfl
    simp only [P,sum_mul,coeff_sum,_root_.sum_apply,coeff_single_mul_apply,one_mul,
      inv_inv,hG,Int.cast_sum,mul_comm z]
  have hPG : P u * G = 0 := by
    apply MonoidAlgebra.ext
    ext z
    rw [hc,he z]; simp
  have hP : (P u)^7 = P (fun i => u i ^ 7) := by
    simp only [P,sum_pow_char 7,single_pow,inv_pow,one_pow]
  have h : P (fun i => u i ^ 7) * G = 0 := by
    rw [← hP, pow_succ, mul_assoc, hPG,mul_zero]
  have hz := congrArg (fun p : MonoidAlgebra (ZMod 7) Circle => p.coeff y) h
  rw [hc,coeff_zero,zero_apply] at hz
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 7).mp hz

private def Short (u : Fin 5 → Circle) (O : Prop) (N : ℕ) : Prop :=
  ∃ g : Circle → ℤ, HasFiniteSupport g ∧ g ≠ 0 ∧ Null u g ∧
    (O → ∀ y, g (-y) = -g y) ∧ ∀ y, |g y| ≤ N

theorem seventh_kernel {f : Circle → ℂ} {O : Prop}
    (hf : HasFiniteSupport f) (hn : f ≠ 0) (he : Null u f)
    (ho : O → ∀ y, f (-y) = - f y) :
    ∃ g : Circle → ℂ, g 1 ≠ 0 ∧ Null (fun i => (u i)^7) g ∧
      (O → ∀ y, g (-y) = - g y) := by
  classical
  have h : ∃ N, Short u O N := by
    obtain ⟨g,hg,hl,he',ho'⟩ := integral_kernel hf hn he ho
    obtain ⟨N,hN⟩ := (hg.image (fun y => (g y).natAbs)).bddAbove
    refine ⟨N,g,hg,hl,he',ho',fun y => ?_⟩
    by_cases hy : g y = 0
    · simp [hy]
    rw [← Int.natCast_natAbs]
    exact Int.ofNat_le.mpr (hN ⟨y,hy,rfl⟩)
  let N := Nat.find h
  obtain ⟨g,hg,hl,he',ho',hN⟩ : Short u O N := Nat.find_spec h
  obtain ⟨x,hx⟩ := Function.ne_iff.mp hl
  change g x ≠ 0 at hx
  have hpos : 0 < N := by have := hN x; have := abs_pos.mpr hx; omega
  choose b hb using (mod_seven hg he')
  have bz : b = 0 := by
    by_contra hn'
    apply Nat.find_min h (show N - 1 < N by omega)
    refine ⟨b,?_,hn',?_,?_,?_⟩
    · have hs : HasFiniteSupport (fun y => ∑ i, g (y * (u i)^7)) :=
        HasFiniteSupport.sum (f := fun i y => g (y * (u i)^7))
          (fun i => hg.comp_of_injective (Equiv.mulRight ((u i)^7)).injective) _
      simp_rw [hb] at hs
      exact HasFiniteSupport.of_comp (f := fun a : ℤ => 7*a) hs (mul_zero _)
        (mul_right_injective₀ (by decide))
    · intro y
      apply mul_left_cancel₀ (by decide : (7 : ℤ) ≠ 0)
      rw [mul_sum,mul_zero]
      simp_rw [← hb]
      rw [sum_comm]
      exact sum_eq_zero fun i _ => by
        simp_rw [mul_right_comm y _ ((u i)^7)]
        exact he' _
    · intro h' y
      apply mul_left_cancel₀ (by decide : (7 : ℤ) ≠ 0)
      rw [mul_neg,← hb,← hb]
      simp_rw [neg_mul,ho' h',sum_neg_distrib]
    · intro y
      have H : |∑ i, g (y * (u i)^7)| ≤ 5 * (N : ℤ) := by
        refine (abs_sum_le_sum_abs _ _).trans ?_
        simpa [nsmul_eq_mul] using sum_le_card_nsmul univ (fun i => |g (y * (u i)^7)|)
          (N : ℤ) (fun i _ => hN _)
      rw [hb,abs_mul,show |(7 : ℤ)| = 7 by decide] at H
      omega
  refine ⟨fun y => (g (x*y) : ℂ), by simpa using hx, fun y => ?_,fun h' y => ?_⟩
  · simp only [← mul_assoc,← Int.cast_sum,hb,bz,Pi.zero_apply,mul_zero,Int.cast_zero]
  · simp only [mul_neg,ho' h',Int.cast_neg]

end Hepta.Rot
