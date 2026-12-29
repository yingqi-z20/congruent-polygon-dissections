module
public import Hepta.ArcRope

@[expose] public section
noncomputable section
namespace Hepta.Arc
open Complex
open scoped ComplexConjugate

open Q42 Petal
variable {ρ : ℂ}


structure Load where
  a : ℤ
  c : ℤ
  p : ℤ

namespace Load

def paid (v : Load) (t : Param) : ℝ :=
  v.a + v.c*|t.c| + v.p*(|t.x|+2*|t.y|)

def inc (v : Load) (b : Bool) (j : ℤ) : Load :=
  if b then ⟨v.a,v.c,v.p+j*j⟩ else ⟨v.a,v.c+j*j,v.p⟩

def coeff (b : Bool) (t : Param) : ℝ := if b then |t.x|+2*|t.y| else |t.c|

theorem plus (v : Load) (t : Param) (b : Bool) (j : ℤ) :
    (v.inc b j).paid t = v.paid t + (j:ℝ)^2 * coeff b t := by
  cases b <;> simp [inc,paid,coeff] <;> ring

theorem magnitude (h : Compass ρ) (b : Bool) (t : Param) :
    ‖addend b t ρ‖ ≤ coeff b t := by
  cases b
  · simp [coeff,addend]
  · simp only [addend,coeff,ite_true,Param.p]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs]
    have hu := norm_sub_le (ρ^7) (ρ^35)
    rw [h.un,h.un] at hu
    rw [mul_comm]
    exact add_le_add_right (mul_le_mul_of_nonneg_right (by linarith only [hu]) (abs_nonneg _)) _

end Load

def dev (a b p : ℝ) (f : ℝ → ℝ) : ℝ :=
  f ((1-p)*a+p*b) - ((1-p)*f a+p*f b)

def width (a b : ℝ) : ℝ := 3/2*(b-a)^2

theorem scalar_bound (h : Compass ρ) (a b p : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (n : ℕ) (j : ℤ) (z : ℂ) {e : ℝ} (he : ‖z‖ ≤ e) :
    |dev a b p (fun w => (dir ρ w n j * z).re)| ≤ width a b*((j:ℝ)^2*e) := by
  let u := unit ρ ((1-p)*a+p*b)^j - mix p (unit ρ a^j) (unit ρ b^j)
  have hh : dev a b p (fun w => (dir ρ w n j * z).re) = (ρ^n*u*z).re := by
    simp only [dev,dir,u,mix,sub_re,mul_re,mul_im,sub_im,add_re,add_im,one_re,one_im,
      ofReal_re,ofReal_im]
    ring
  rw [hh]
  refine (abs_re_le_norm _).trans ?_
  rw [norm_mul,norm_mul,h.un,one_mul,← mul_assoc]
  exact mul_le_mul (signed_secant h a b p hp hp' j) he (norm_nonneg _) (by unfold width; positivity)

def Rope.weight : Rope → ℤ → Load
  | .seed _ _,j => ⟨j*j,0,0⟩
  | .roll s r,j => r.weight (if s.rev then -j else j)
  | .tilt k r,j => r.weight (j+k)
  | .move part _ r,j => (r.weight j).inc part j

theorem Rope.deviation (h : Compass ρ) (t : Param) (r : Rope) (hv : r.valid) (n : ℕ) (j : ℤ)
    (a b p : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1) :
    |dev a b p (r.proj ρ t n j)| ≤ width a b*(r.weight j).paid t := by
  unfold proj
  induction r generalizing n j with
  | seed i k =>
    simpa [val,weight,Load.paid,pow_two] using scalar_bound h a b p hp hp' n j _
      (frame_disk (Plane.seed_mem h i k hv))
  | roll s r ih => simp only [val,turn h,weight];exact ih hv _ _
  | tilt k r ih => simp only [val,skew h,weight];exact ih hv _ _
  | move part neg r ih =>
    let z := if neg then -addend part t ρ else addend part t ρ
    have he : ‖z‖ ≤ Load.coeff part t := by
      unfold z
      split <;> simpa using Load.magnitude h part t
    have hb := scalar_bound h a b p hp hp' n j z he
    have eq : dev a b p (fun w => (dir ρ w n j * val ρ t w (move part neg r)).re) =
        dev a b p (fun w => (dir ρ w n j * val ρ t w r).re)
        + dev a b p (fun w => (dir ρ w n j * z).re) := by
      simp only [dev,val,mul_add,add_re,z]
      ring
    rw [eq,weight,Load.plus,mul_add]
    exact addAbs (ih hv n j) hb

end Hepta.Arc

