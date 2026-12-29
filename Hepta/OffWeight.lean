module
public import Hepta.OffCord

@[expose] public section
noncomputable section
namespace Hepta.Offset
open Complex
open scoped ComplexConjugate

open Q42 Petal Arc
variable {ρ : ℂ}

structure Weight where
  a : ℤ
  c : ℤ
  p : ℤ
  e : ℤ

namespace Weight

def paid (v : Weight) (t : Param4) : ℝ :=
  v.a + v.c*|t.c| + v.p*(|t.x|+2*|t.y|) + v.e*|t.e|

def inc (v : Weight) (b : Part) (j : ℤ) : Weight :=
  match b with
  | .c => ⟨v.a,v.c+j*j,v.p,v.e⟩
  | .p => ⟨v.a,v.c,v.p+j*j,v.e⟩
  | .e => ⟨v.a,v.c,v.p,v.e+j*j⟩

def coeff (b : Part) (t : Param4) : ℝ :=
  match b with
  | .p => |t.x|+2*|t.y|
  | .c => |t.c|
  | .e => |t.e|

theorem plus (v : Weight) (t : Param4) (b : Part) (j : ℤ) :
    (v.inc b j).paid t = v.paid t + (j:ℝ)^2 * coeff b t := by
  cases b <;> simp [inc,paid,coeff] <;> ring

theorem magnitude (h : Compass ρ) (b : Part) (t : Param4) :
    ‖amount b t ρ‖ ≤ coeff b t := by
  cases b
  · simp [coeff,amount]
  · exact Arc.Load.magnitude h true t.toParam
  · simp [coeff,amount]

end Weight

def Cord.weight : Cord → ℤ → Weight
  | .seed _ _,j => ⟨j*j,0,0,0⟩
  | .roll s r,j => r.weight (if s.rev then -j else j)
  | .tilt k r,j => r.weight (j+k)
  | .move part _ r,j => (r.weight j).inc part j

theorem Cord.deviation (h : Compass ρ) (t : Param4) (r : Cord) (hv : r.valid) (n : ℕ) (j : ℤ)
    (a b p : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1) :
    |dev a b p (r.proj ρ t n j)| ≤ width a b*(r.weight j).paid t := by
  unfold proj
  induction r generalizing n j with
  | seed i k =>
    simpa [val,weight,Weight.paid,pow_two] using scalar_bound h a b p hp hp' n j _
      (frame_disk (seed_ok h i k hv))
  | roll s r ih => simp only [val,Rope.turn h,weight];exact ih hv _ _
  | tilt k r ih => simp only [val,Rope.skew h,weight];exact ih hv _ _
  | move part neg r ih =>
    let z := if neg then -amount part t ρ else amount part t ρ
    have he : ‖z‖ ≤ Weight.coeff part t := by
      unfold z
      split <;> simpa using Weight.magnitude h part t
    have hb := scalar_bound h a b p hp hp' n j z he
    have eq : dev a b p (fun w => (Arc.dir ρ w n j * val ρ t w (move part neg r)).re) =
        dev a b p (fun w => (Arc.dir ρ w n j * val ρ t w r).re)
        + dev a b p (fun w => (Arc.dir ρ w n j * z).re) := by
      simp only [dev,val,mul_add,add_re,z]
      ring
    rw [eq,weight,Weight.plus,mul_add]
    exact addAbs (ih hv n j) hb

end Hepta.Offset


