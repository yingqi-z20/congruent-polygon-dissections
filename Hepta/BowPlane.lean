module
public import Hepta.BowForm

@[expose] public section
noncomputable section
namespace Hepta.Bow
open Complex
open scoped ComplexConjugate

open Real (pi)
open Q42 Gap Mix


structure Point where
  t : ℂ
  z : ℝ
  zlow : 0≤z
  zhigh : z≤1
  size : ‖t‖≤3

def Plane.val (p : Plane) (u : Point) := p.a*u.t.re+p.b*u.t.im+p.c*u.z
def Plane.holds (p : Plane) (u : Point) : Prop := p.val u≤(p.d:ℝ)

variable {p q : Plane} {u : Point}

theorem Plane.zero_holds : Plane.zero.holds u := by simp [holds,val,zero]

theorem Plane.add_val (p q : Plane) (u : Point) : (p.add q).val u=p.val u+q.val u := by
  simp only [val,add,Int.cast_add]
  ring

theorem Plane.holds.add (hp : p.holds u) (hq : q.holds u) : (p.add q).holds u := by
  rw [holds,add_val]
  simpa only [Plane.add,Int.cast_add] using add_le_add hp hq

theorem Plane.holds.times (hp : p.holds u) (n : ℕ) : (p.times n).holds u := by
  have h := mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg (α:=ℝ) n)
  simp only [holds,val,Plane.times,Int.cast_mul,Int.cast_natCast]
  unfold val at h
  linarith only [h]

theorem Point.rx (u : Point) : |u.t.re|≤3 := (abs_re_le_norm _).trans u.size
theorem Point.iy (u : Point) : |u.t.im|≤3 := (abs_im_le_norm _).trans u.size
theorem Point.az (u : Point) : |u.z|≤1 := by rw [abs_of_nonneg u.zlow];exact u.zhigh

theorem Plane.conflict (hp : p.holds u) (he : p.reject) : False := by
  have hb : (p.d:ℝ)+3*|(p.a:ℝ)|+3*|(p.b:ℝ)|+max 0 (-(p.c:ℝ))<0 := by
    exact_mod_cast (of_decide_eq_true he : p.d+3*|p.a|+3*|p.b|+max 0 (-p.c)<0)
  have h₁ := neg_le_abs (p.a*u.t.re) |>.trans_eq (abs_mul ..)
  have h₂ := neg_le_abs (p.b*u.t.im) |>.trans_eq (abs_mul ..)
  have h₃ : -(p.c:ℝ)*u.z≤max 0 (-(p.c:ℝ)) := by
    rcases le_total 0 (p.c:ℝ) with h|h
    · exact (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr h) u.zlow).trans (le_max_left ..)
    exact (mul_le_of_le_one_right (neg_nonneg.mpr h) u.zhigh).trans (le_max_right ..)
  rw [holds,val] at hp
  linarith only [hp,hb,h₃,h₁.trans (mul_le_mul_of_nonneg_left u.rx (abs_nonneg _)),
    h₂.trans (mul_le_mul_of_nonneg_left u.iy (abs_nonneg _))]

def Kind.bias (k : Kind) (n : ℤ) (u : Point) : ℝ :=
  match k with
  | .inner => -u.z*Real.cos (n/14*pi)
  | .tangent => 0
  | _ => (ray (n/14)*u.t).re

def Kind.move (k : Kind) (u : Point) : ℂ :=
  match k with
  | .pin => ↑u.z
  | .mirror => -conj u.t
  | _ => -u.t

def Kind.limit (k : Kind) : ℝ := if k=.tangent then 0 else Real.cos (1/7*pi)

def Shot.holds (s : Shot) (a : Angles) (u : Point) : Prop :=
  let W := ray (s.v/14)+s.k.move u
  ‖W‖≤2 ∧ s.k.bias s.normal u + (ray (s.angle.eval a)*W).re ≤ s.k.limit

end Hepta.Bow

