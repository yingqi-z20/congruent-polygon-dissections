module
public import Hepta.FineRope
public import Hepta.ArcDeviation

@[expose] public section
noncomputable section
namespace Hepta.Fine
open Complex
open scoped ComplexConjugate

open Q42

open Petal Arc

theorem scalar (a b p : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (n : ℕ) (j : ℤ) (z : ℂ) {e : ℝ} (he : ‖z‖ ≤ e) :
    |dev a b p (fun w => (dir w n j * z).re)| ≤ width a b*((j:ℝ)^2*e) := by
  have hh := scalar_bound main a b p hp hp' 0 j (ζ^n*z)
    (show ‖ζ^n*z‖ ≤ e by rwa [norm_mul,un,one_mul])
  have ht (w : ℝ) : dir w n j * z = Arc.dir ρ w 0 j * (ζ^n*z) := by
    rw [dir,Arc.dir,pow_zero]; ring
  simpa only [ht] using hh

def Rope.weight : Rope → ℤ → Load
  | .seed _ _,j => ⟨j*j,0,0⟩
  | .roll s r,j => r.weight (if s.rev then -j else j)
  | .tilt k r,j => r.weight (j+k)
  | .move part _ r,j => (r.weight j).inc part j

theorem Rope.deviation (t : Param) (r : Rope) (hv : r.valid) (n : ℕ) (j : ℤ)
    (a b p : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1) :
    |dev a b p (r.proj t n j)| ≤ width a b*(r.weight j).paid t := by
  unfold proj
  induction r generalizing n j with
  | seed i k =>
    simpa [val,weight,Load.paid,pow_two] using scalar a b p hp hp' n j _
      (frame_disk (Plane.seed_mem main i k hv))
  | roll s r ih => simp only [val,turn,weight];exact ih hv _ _
  | tilt k r ih => simp only [val,skew,weight];exact ih hv _ _
  | move part neg r ih =>
    let z := if neg then -addend part t ρ else addend part t ρ
    have he : ‖z‖ ≤ Load.coeff part t := by
      unfold z
      split <;> simpa using Load.magnitude main part t
    have hb := scalar a b p hp hp' n j z he
    have eq : dev a b p (fun w => (dir w n j * val t w (move part neg r)).re) =
        dev a b p (fun w => (dir w n j * val t w r).re)
        + dev a b p (fun w => (dir w n j * z).re) := by
      simp only [dev,val,mul_add,add_re,z]
      ring
    rw [eq,weight,Load.plus,mul_add]
    exact addAbs (ih hv n j) hb

end Hepta.Fine


