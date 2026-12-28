module
public import Hepta.TripleOrbit

@[expose] public section
noncomputable section
namespace Hepta.Mirror.Hub
open Complex Jet
open scoped ComplexConjugate

open Gr Finset
variable (M : Hub) {j k : ℕ}

open Petal
open scoped Classical
variable {p : ℂ} (w : Germ M.L p) (g : Iso)

theorem turns {x : Circle} (hx : x^M.h=1) : x^M.F.m=1 := by
  obtain ⟨q,hq⟩ := (show M.h ∣ M.F.m from M.F.hm)
  rw [hq,pow_mul,hx,one_pow]

theorem roots : M.a^M.h=1 ∧ M.b^M.h=1 ∧ M.sep^M.h=1 := by
  obtain ⟨ha,hb⟩ := M.rel.mp (dvd_refl M.h)
  exact ⟨ha,hb,by rw [sep,div_pow,ha,hb,div_one]⟩

theorem band_move (f : Circle → ℂ) (j) {x : Circle} (hx : x^M.h=1) :
    Cycle.fourier (m:=M.F.m) j (fun y => f (y.val*x)) =
      ((x:ℂ)^j)⁻¹ * Cycle.fourier (m:=M.F.m) j (fun y => f y.val) :=
  Cycle.shift j (fun y => f y.val) ⟨x,M.turns hx⟩

theorem band_period {f : Circle → ℂ} {x : Circle} (hx : x^M.h=1)
    (hf : ∀ y, f (y*x) = f y)
    (he : Cycle.fourier (m:=M.F.m) j (fun y => f y.val) ≠ 0) : x^j=1 := by
  have h := M.band_move f j hx
  simp only [hf] at h
  apply Circle.ext
  rw [Circle.coe_pow,Circle.coe_one,← inv_eq_one]
  exact mul_right_cancel₀ he (h.symm.trans (one_mul _).symm)

theorem pile_band (hj : M.sep^j=1) :
    Cycle.fourier (m:=M.F.m) j (fun y => (M.pile w g y.val false:ℂ)) =
      3*M.band w g j false := by
  let f := fun x => (M.q w g x false:ℂ)
  have h (f : Circle → ℂ) : Cycle.fourier (m:=M.F.m) j (fun y => f (y.val*M.sep)) =
      Cycle.fourier (m:=M.F.m) j (fun y => f y.val) := by
    rw [M.band_move _ _ M.roots.2.2,← Circle.coe_pow,hj,Circle.coe_one,inv_one,one_mul]
  let F (f : Circle → ℂ) := Cycle.fourier (m:=M.F.m) j (fun y => f y.val)
  have ha : (fun y : Cycle M.F.m => (M.pile w g y.val false:ℂ)) =
      (fun y => f y.val) + (fun y => f (y.val*M.sep)) +
        (fun y => f (y.val*M.sep*M.sep)) := by
    funext y
    simp [pile,f]
  rw [ha,map_add,map_add,h (fun x => f (x*M.sep)),h f]
  change F f + F f + F f = 3*F f
  ring

theorem pile_order (hs : M.sep^3=1) (hj : M.sep^j=1) (he : M.echo j) : M.h ∣ j*2 := by
  obtain ⟨p,w,g,hg⟩ := he
  have ht := M.pile_band w g hj
  have hp : (M.a^2)^M.h=1 := by rw [pow_right_comm,M.roots.1,one_pow]
  have h : (M.a^2)^j=1 := M.band_period (f:=fun d => (M.pile w g d false:ℂ)) hp
    (fun y => by rw [M.pile_period w g hs]) (by rw [ht];exact mul_ne_zero (by norm_num) hg)
  rw [pow_right_comm] at h
  rw [sep,div_pow,div_eq_one] at hj
  exact M.rel.mpr (by rw [pow_mul,pow_mul,← hj];exact ⟨h,h⟩)

end Hepta.Mirror.Hub

