module

public import Poly.DirectSixRootsBase

@[expose] public section

/-! Odd-order roots satisfy the same vanishing relation after squaring.
The first two elementary symmetric coefficients therefore vanish. Their
reciprocals account for the fourth and fifth coefficients. Thus the
monic polynomial with the six given roots is a polynomial in X^3. -/

noncomputable section
namespace Poly.DirectSix.Roots
open Complex Hepta Finset
open scoped ComplexConjugate

namespace Cube

/-- The three elementary symmetric coefficients in a triple. -/
structure Triple where
  s : ℂ
  p : ℂ
  a : ℂ

def triple (x y z : ℂ) : Triple := ⟨x+y+z,x*y+y*z+z*x,x*y*z⟩

def Triple.eval (T : Triple) (u : ℂ) := u^3 - T.s*u^2 + T.p*u - T.a

theorem eval_triple (x y z u : ℂ) : (triple x y z).eval u = (u-x)*(u-y)*(u-z) := by
  simp only [Triple.eval,triple]
  ring

def Triple.unit (T : Triple) := T.a * conj T.s = T.p ∧ T.a * conj T.p = T.s

private theorem prod {x : ℂ} (hx : ‖x‖=1) : x*conj x=1 := by
  rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,hx]
  simp

private theorem unit_triple {x y z : ℂ} (hx : ‖x‖=1) (hy : ‖y‖=1) (hz : ‖z‖=1) :
    (triple x y z).unit := by
  simp only [Triple.unit,triple,map_add,map_mul]
  constructor
  · linear_combination y*z*prod hx + x*z*prod hy + x*y*prod hz
  · linear_combination (z*y*conj y + y)*prod hx + (x*z*conj z + z)*prod hy +
      (y*x*conj x + x)*prod hz

private theorem eval_product (T U : Triple) (ht : T.unit) (hu : U.unit)
    (h₁ : T.s + U.s = 0) (h₂ : T.p + U.p + T.s*U.s = 0) (x : ℂ) :
    T.eval x * U.eval x =
      (x^3)^2 - (T.a + U.a + T.s*U.p + T.p*U.s)*x^3 + T.a*U.a := by
  have h₄ : T.a*U.s + T.s*U.a + T.p*U.p = 0 := by
    have h := congrArg (conj : ℂ → ℂ) h₂
    simp only [map_add,map_mul,map_zero] at h
    calc
      _ = T.a*(U.a*conj U.p) + (T.a*conj T.p)*U.a + (T.a*conj T.s)*(U.a*conj U.s) := by
        rw [ht.1,ht.2,hu.1,hu.2]
      _ = 0 := by linear_combination T.a*U.a*h
  have h₅ : T.a*U.p + T.p*U.a = 0 := by
    have h := congrArg (conj : ℂ → ℂ) h₁
    simp only [map_add,map_zero] at h
    calc
      _ = T.a*(U.a*conj U.s) + (T.a*conj T.s)*U.a := by rw [ht.1,hu.1]
      _ = 0 := by linear_combination T.a*U.a*h
  unfold Triple.eval
  linear_combination -x^5*h₁ + x^4*h₂ + x^2*h₄ - x*h₅

theorem exists_of_cube (x : Fin 6 → ℂ) (hx : ∀ i, ‖x i‖=1)
    (hs : ∑ i, x i = 0) (hs₂ : ∑ i, x i ^ 2 = 0) {w : ℂ} (hw : w^3 = x 0 ^ 3) :
    ∃ i, x i = w := by
  let T := triple (x 0) (x 1) (x 2)
  let U := triple (x 3) (x 4) (x 5)
  simp [Fin.sum_univ_succ] at hs hs₂
  have h₁ : T.s + U.s = 0 := by simpa [T,U,triple,add_assoc] using hs
  have h₂ : T.p + U.p + T.s*U.s = 0 := by
    simp only [T,U,triple] at h₁ ⊢
    linear_combination (x 0+x 1+x 2+x 3+x 4+x 5)/2*h₁ - hs₂/2
  have h := eval_product T U (unit_triple (hx 0) (hx 1) (hx 2))
    (unit_triple (hx 3) (hx 4) (hx 5)) h₁ h₂
  have he : T.eval w * U.eval w = 0 := by
    rw [h,hw,← h]
    simp [T,eval_triple]
  simp only [T,U,eval_triple,mul_eq_zero,sub_eq_zero] at he
  rcases he with ((h|h)|h)|((h|h)|h)
  · exact ⟨0,h.symm⟩
  · exact ⟨1,h.symm⟩
  · exact ⟨2,h.symm⟩
  · exact ⟨3,h.symm⟩
  · exact ⟨4,h.symm⟩
  · exact ⟨5,h.symm⟩

end Cube
end Poly.DirectSix.Roots
