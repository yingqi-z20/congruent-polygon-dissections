module
public import Hepta.FineSlope
public import Hepta.ArcBand

@[expose] public section
noncomputable section
namespace Hepta.Fine
open Complex
open scoped ComplexConjugate

open Q42

open Petal Arc

namespace Rope

def upper (x : ℤ) (r : Rope) (k : ℕ) :=
  (r.read x (30*(6*k+3)) 0).add Plane.level.flip

def band (u : Segment) (r : Rope) (k : ℕ) : Band :=
  ⟨r.upper u.l k,r.upper u.r k,r.weight 0⟩

def test (t : Param) (r : Rope) (k : ℕ) (w : ℝ) :=
  (r.proj t (30*(6*k+3)) 0 w - (ρ^3).re)*H*16

theorem test_ok {t : Param} (ht : t.bounded) (u : Segment)
    (r : Rope) (hv : r.valid) (k : ℕ) :
    (r.band u k).tracks u t (r.test t k) := by
  have he (x) : (r.upper x k).tracks t (r.test t k (eval x)) :=
    Plane.eq ((r.read_ok ht x hv (30*(6*k+3)) 0).add (Plane.level_ok main t).flip)
      (by unfold test; ring)
  refine ⟨he _,he _,fun p hp hp' => ?_⟩
  have ha := deviation t r hv (30*(6*k+3)) 0 (eval u.l) (eval u.r) p hp hp'
  have hh : dev (eval u.l) (eval u.r) p (r.test t k) =
      dev (eval u.l) (eval u.r) p (r.proj t (30*(6*k+3)) 0)*H*16 := by
    unfold dev test
    ring
  rw [hh,abs_mul,abs_mul,abs_of_pos Hpos,abs_of_pos (by norm_num : (0:ℝ)<16)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ha Hpos.le) (by norm_num)

theorem test_eq {t : Param} (r : Rope) (k : ℕ) (x : ℝ) :
    r.test t k x = ((ρ^(6*k+3)*r.val t x).re-(ρ^3).re)*((H:ℝ)*16) := by
  simp only [test,proj,dir,zpow_zero,mul_one,mul_assoc,pow_mul ζ 30,thirtieth]

end Rope
end Hepta.Fine


