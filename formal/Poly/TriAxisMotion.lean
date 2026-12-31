module

public import Poly.TriAxisJump

@[expose] public section

/-! The two independent coordinate signs. A vertical reflection reverses
the sign of horizontal length jumps but preserves endpoint jumps. -/
noncomputable section
namespace Poly.TriAxis
open Set Hepta Complex Filter
open scoped ComplexConjugate

variable {P : Set ℂ}

private theorem touch_flip (P : Set ℂ) (z d e : ℂ) :
    Touch (Hepta.flip P) (conj z) d e ↔ Touch P z (conj d) (conj e) := by
  simp only [Touch,probe,frequently_bind,frequently_map,Hepta.flip,mem_image]
  have h (a b : ℝ) : (∃ w ∈ P, conj w = conj z + a • d + b • e) ↔
      z + a • conj d + b • conj e ∈ P := by
    rw [show conj z + a • d + b • e = conj (z + a • conj d + b • conj e) by
      simp [real_smul]]
    simp only [(starRingEnd ℂ).injective.eq_iff,exists_eq_right]
  simp_rw [h]

theorem tip_flip (P : Set ℂ) (z d : ℂ) :
    tip (Hepta.flip P) (conj z) d = -tip P z (conj d) := by
  simp only [tip,jump,touch_flip,map_neg,map_mul,conj_I,mul_neg,neg_neg]
  abel

def opp (P : Set ℂ) := Neg.neg '' P

private theorem tip_opp (P : Set ℂ) (z d : ℂ) :
    tip (opp P) (-z) d = tip P z d := by
  have he : opp P = turn (-1) P := by simp [opp,turn]
  rw [he,tip_turn]
  simp [tip,div_neg,add_comm]

private theorem moments_opp (P : Set ℂ) (d : ℂ) (w : ℂ → Series) :
    moments (opp P) d w = moments P d (fun z => w (-z)) := by
  unfold moments
  rw [← finsum_comp_equiv (Equiv.neg ℂ)]
  simp only [Equiv.neg_apply,tip_opp]

private theorem moments_flip (P : Set ℂ) (d : ℂ) (w : ℂ → Series) :
    moments (Hepta.flip P) d w = -moments P (conj d) (fun z => w (conj z)) := by
  unfold moments
  rw [← finsum_comp_equiv conjLIE.toEquiv]
  have he (z : ℂ) : conjLIE.toEquiv z = conj z := rfl
  simp only [he,tip_flip,neg_smul,finsum_neg_distrib]

private theorem moments_rev (P : Set ℂ) (d : ℂ) (w : ℂ → Series) :
    rev (moments P d w) = moments P d (fun z => rev (w z)) := by
  change rev.toAddEquiv (∑ᶠ z, tip P z d • w z) = _
  rw [AddEquiv.map_finsum]
  exact finsum_congr fun z => map_zsmul _ _ _

theorem K_opp (P : Set ℂ) (d : ℂ) : K (opp P) d = rev (K P d) := by
  simp [K,moments_opp,moments_rev]

theorem K_flip (P : Set ℂ) (d : ℂ) :
    K (Hepta.flip P) d = -rev (K P (conj d)) := by
  simp [K,moments_flip,moments_rev]

theorem J_opp (P : Set ℂ) : J (opp P) = -rev (J P) := by
  simp [J,moments_opp,moments_rev,neg_div,neg_mul]
  simp only [moments,smul_neg,finsum_neg_distrib]

theorem J_flip (P : Set ℂ) : J (Hepta.flip P) = -rev (J P) := by
  simp [J,moments_flip,moments_rev,map_ofNat]

theorem U_opp (P : Set ℂ) : U (opp P) = rev (U P) := by simp [U,K_opp]

theorem U_flip (P : Set ℂ) : U (Hepta.flip P) = rev (U P) := by
  simp [U,K_flip]
  ring

def orient : Bool → Bool → Iso
  | false,false => IsometryEquiv.refl ℂ
  | false,true => conjLIE.toIsometryEquiv
  | true,false => conjLIE.toIsometryEquiv.trans (IsometryEquiv.neg ℂ)
  | true,true => IsometryEquiv.neg ℂ

@[simp] theorem orient_re (x y : Bool) (z : ℂ) :
    (orient x y z).re = if x then -z.re else z.re := by
  cases x <;> cases y <;> simp [orient]
  rfl

@[simp] theorem orient_im (x y : Bool) (z : ℂ) :
    (orient x y z).im = if y then -z.im else z.im := by
  cases x <;> cases y <;> simp [orient]
  rfl

@[simp] theorem orient_add (x y : Bool) (z w : ℂ) :
    orient x y (z+w) = orient x y z + orient x y w := by
  apply Complex.ext <;> simp <;> split <;> abel

@[simp] theorem orient_zero (x y : Bool) : orient x y 0 = 0 := by
  apply Complex.ext <;> simp

theorem orient_comp (x y u v : Bool) (z : ℂ) :
    orient x y (orient u v z) = orient (x ^^ u) (y ^^ v) z := by
  apply Complex.ext
  · cases x <;> cases u <;> simp
  · cases y <;> cases v <;> simp

theorem orient_image (x y : Bool) (P : Set ℂ) : orient x y '' P =
    (if x then opp else id) (if x ^^ y then Hepta.flip P else P) := by
  cases x <;> cases y
  · exact image_id _
  · rfl
  · exact (image_image Neg.neg (starRingEnd ℂ) P).symm
  · rfl

theorem J_orient (x y : Bool) (P : Set ℂ) :
    J (orient x y '' P) = if y then -rev (J P) else J P := by
  rw [orient_image]
  cases x <;> cases y <;> simp [J_opp,J_flip]

theorem U_orient (x y : Bool) (P : Set ℂ) :
    U (orient x y '' P) = if y then rev (U P) else U P := by
  rw [orient_image]
  cases x <;> cases y <;> simp [U_opp,U_flip]

/-- A placement with independent signs on the two coordinates. -/
structure Pose where
  x : Bool
  y : Bool
  t : ℂ

namespace Pose

def iso (g : Pose) := (orient g.x g.y).trans (IsometryEquiv.addLeft g.t)
def shiftBy (t : ℂ) : Pose := ⟨false,false,t⟩
def inv (g : Pose) : Pose := ⟨g.x,g.y,-(orient g.x g.y g.t)⟩
def comp (g h : Pose) : Pose :=
  ⟨g.x ^^ h.x,g.y ^^ h.y,g.t + orient g.x g.y h.t⟩

variable (g h : Pose)

theorem apply (z : ℂ) : g.iso z = g.t + orient g.x g.y z := rfl

@[simp] theorem re (z : ℂ) : (g.iso z).re = g.t.re + if g.x then -z.re else z.re := by
  rw [apply,add_re,orient_re]

@[simp] theorem im (z : ℂ) : (g.iso z).im = g.t.im + if g.y then -z.im else z.im := by
  rw [apply,add_im,orient_im]

@[simp] theorem shiftBy_apply (t z : ℂ) : (shiftBy t).iso z = t + z := rfl

@[simp] theorem comp_apply (z : ℂ) : (g.comp h).iso z = g.iso (h.iso z) := by
  simp only [apply,orient_add,orient_comp,comp,add_assoc]

@[simp] theorem inv_apply (z : ℂ) : g.inv.iso (g.iso z) = z := by
  simp [apply,inv,orient_comp]
  rfl

theorem eq_of_eval {g h : Pose} (hx : g.x = h.x) (hy : g.y = h.y)
    {z : ℂ} (he : g.iso z = h.iso z) : g = h := by
  rw [apply,apply,hx,hy] at he
  obtain ⟨x,y,t⟩ := g
  obtain ⟨x',y',t'⟩ := h
  have ht : t = t' := add_right_cancel he
  change x = x' at hx
  change y = y' at hy
  rw [ht,hx,hy]

theorem image (P : Set ℂ) : g.iso '' P = shift g.t (orient g.x g.y '' P) := by
  rw [shift,image_image]; rfl

theorem J_image (hp : Region P) : J (g.iso '' P) =
    Y g.t.im * (if g.y then -rev (J P) else J P) := by
  rw [image,J_shift (hp.image _),J_orient]

theorem U_image (P : Set ℂ) : U (g.iso '' P) =
    Y g.t.im * (if g.y then rev (U P) else U P) := by
  rw [image,U_shift,U_orient]

end Pose
end Poly.TriAxis
