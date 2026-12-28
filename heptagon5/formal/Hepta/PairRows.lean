module
public import Hepta.IntegralBasis
public import Hepta.AxisChoice

@[expose] public section
noncomputable section
namespace Hepta.Mirror.Frame
open Complex Jet
open scoped ComplexConjugate

open Gr Finset
variable (F : Frame) {j k : ℕ}

open Matrix

def actionAt (f : View → Mass) (b : Bool) (x : Circle) (a : Placement) :=
  X (a.vec (b,x)) * f (a.perm (b,x))

theorem one_pair (f : View → Mass) (b : Bool) (x : Circle) :
    actionAt f b x one + actionAt f b x flip = f (false,x)+f (true,x) := by
  cases b <;> simp [actionAt,one,flip,Placement.vec,vect,Placement.perm,follow,Equiv.prodShear,add_comm]

theorem action_split (f : View → Mass) (b : Bool) (x : Circle) (a : Placement) :
    actionAt f b x a =
    (if a.rev=b then X ((x:ℂ)*a.alignedT) * f (false,x*a.alignedU) else 0) +
      (if a.rev=(!b) then X ((x:ℂ)*conj a.alignedT) * f (true,x*a.alignedU⁻¹) else 0) := by
  cases b <;> cases h : a.rev <;>
    simp [actionAt,Placement.vec,vect,Placement.perm,follow,Equiv.prodShear,
      Placement.alignedT,Placement.alignedU,h]

theorem pair_rows (f : View → Mass) (b : Bool) (x : Cycle F.m) :
    (F.D.matrix *ᵥ (f ∘ F.D.col)) (b,x) =
    f (false,x.val) + f (true,x.val) +
      (∑ i ∈ F.batch b, X ((x.val:ℂ)*F.t i) * f (false,x.val*F.u i)) +
      ∑ i ∈ F.batch (!b), X ((x.val:ℂ)*conj (F.t i)) * f (true,x.val*(F.u i)⁻¹) := by
  have hr : F.D.row (b,x) = (b,x.val) := by
    simp [Diagram.row,Diagram.axis,D]
  rw [F.D.apply_matrix]
  simp only [Function.comp_apply,F.D.match_perm,hr]
  change (∑ i, actionAt f b x.val (pack F.P i)) = _
  rw [pack_sum,← add_assoc,one_pair]
  simp only [action_split,sum_add_distrib,← sum_filter,batch,t,u,add_assoc]

/-- Moving the origin of the two channels to the common input point -A. -/
def moved (A : ℂ) (f g : Circle → ℤ) (v : View) : Mass :=
  if v.1 then X (-((v.2:ℂ)*conj A)) * g v.2 else X (-((v.2:ℂ)*A)) * f v.2

theorem moved_rows {C A : ℂ} (hc : F.Common C A) (f g : Circle → ℤ) (b) (x : Cycle F.m) :
    (F.D.matrix *ᵥ (moved A f g ∘ F.D.col)) (b,x) =
      X (-((x.val:ℂ)*A)) * f x.val + X (-((x.val:ℂ)*conj A)) * g x.val +
      X ((x.val:ℂ)*C) * (↑(∑ i ∈ F.batch b, f (x.val*F.u i) : ℤ) : Mass) +
      X ((x.val:ℂ)*conj C) * (↑(∑ i ∈ F.batch (!b), g (x.val*(F.u i)⁻¹) : ℤ) : Mass) := by
  rw [F.pair_rows]
  simp only [moved,Bool.false_eq_true,↓reduceIte,Int.cast_sum,mul_sum]
  have he (x : Circle) (i : Fin 3) :
      X ((x:ℂ)*F.t i) * X (-((↑(x*F.u i):ℂ)*A)) = X ((x:ℂ)*C) := by
    rw [X_mul,hc,Circle.coe_mul];congr 1;ring
  have hd (x : Circle) (i : Fin 3) :
      X ((x:ℂ)*conj (F.t i)) * X (-((↑(x*(F.u i)⁻¹):ℂ)*conj A)) = X ((x:ℂ)*conj C) := by
    rw [X_mul,hc,map_add,map_mul,Circle.coe_mul,Circle.coe_inv,inv_eq_conj (Circle.norm_coe _)]
    congr 1
    ring
  simp only [← mul_assoc,he,hd]

end Hepta.Mirror.Frame

