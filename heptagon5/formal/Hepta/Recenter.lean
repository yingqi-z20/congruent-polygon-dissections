module
public import Hepta.AffineSlices

@[expose] public section
noncomputable section
namespace Hepta.Pencil
open Complex Jet
open scoped ComplexConjugate

open Module Function

variable {C A a z : ℂ} {m n u v w : Duo}

def offsetDuo (A : ℂ) (u v : Duo) := duo (v false + A*u false) (v true + conj A*u true)

def force (a C A z : ℂ) (u : Duo) :=
  (z*A-C*a)*u false + (conj A-z*conj C*conj a)*u true

def pairRows (m v : Duo) (z e : ℂ) :=
  ∀ b, (z+m b)*v false+(1+z*conj (m (!b)))*v true=e

theorem pairRows.diff {e} (h : pairRows m v z e) :
    sliceDiff m*v false = z*conj (sliceDiff m)*v true := by
  rw [sliceDiff_apply,map_sub]
  have h₀ := h false
  have h₁ := h true
  simp only [Bool.not_false,Bool.not_true] at h₀ h₁
  linear_combination h₀ - h₁

theorem angular_reset (m : Duo) (b : Bool) :
    (z+m b)*offsetDuo A u v false + (1+z*conj (m (!b)))*offsetDuo A u v true - force a C A z u =
    ((z+m b)*v false+(1+z*conj (m (!b)))*v true) +
     ((C*a+A*m b)*u false + z*conj (C*a + A*m (!b))*u true) := by
  simp only [offsetDuo,duo_true,duo_false,force,map_add,map_mul]
  ring

end Hepta.Pencil

namespace Hepta.Mirror.Frame
open Pencil Jet
open scoped ComplexConjugate
variable {F : Frame} {s : ℕ} {A C z : ℂ} {v : State}

theorem field_slope (F : Frame) (s) :
    sliceDiff (F.component s) = F.delta s 0 0 := by
  rw [sliceDiff_apply,delta,F.slice_zero,F.slice_zero]

theorem level (ha : F.D.agrees s) (b) : F.component s b = F.component s false := by
  cases b
  · rfl
  exact (F.eq_parts.mp ha).symm

theorem Law.primary (h : F.Law s z v) (ha : F.D.agrees s) :
    (z+F.component s false)*v.1 false+(1+z*conj (F.component s false))*v.1 true=0 := by
  simpa only [beam_apply,gate,pow_zero,mul_one,one_mul,F.slice_zero,level ha] using h.angular

theorem Law.rear (h : F.Law s z v) (ha : F.D.agrees s) (hs : 1≤s) (hc : F.Common C A) :
    pairRows (F.component (s-1)) (offsetDuo (conj A) v.1 v.2.1) z
      (force (F.component s false) (conj C) (conj A) z v.1) := by
  intro b
  rw [← sub_eq_zero,angular_reset]
  have e := congrFun h.before b
  simpa [beam_apply,gate,F.slice_zero,hc.back hs,level ha] using e

theorem Law.front (h : F.Law s z v) (ha : F.D.agrees s) (hc : F.Common C A) :
    pairRows (F.component (s+1)) (offsetDuo A v.1 v.2.2) z
      (force (F.component s false) C A z v.1) := by
  intro b
  rw [← sub_eq_zero,angular_reset]
  have e := congrFun h.after b
  simpa [beam_apply,gate,F.slice_zero,hc.forward,level ha] using e

end Hepta.Mirror.Frame

