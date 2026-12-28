module
public import Hepta.HighSigns

@[expose] public section
noncomputable section
namespace Hepta.Mirror.Hub
open Complex Jet
open scoped ComplexConjugate

open Gr Finset
variable (M : Hub) {j k : ℕ}

open Petal Q42
open scoped Classical
variable {p : ℂ} (w : Germ M.L p) (g : Iso) (d : Circle) (b : Bool)


def sample (g : Iso) (d : Circle) (b : Bool) :=
  (g.trans (rotation d).toIsometryEquiv).trans (mirror b)

theorem sample_apply (z) : sample g d b z = swapConj b (d*g z) := by cases b <;> rfl

def place (g : Iso) (d : Circle) (b : Bool) :=
  ((g.trans (rotation d).toIsometryEquiv).trans (IsometryEquiv.addLeft (M.c:ℂ))).trans
    (mirror b)

theorem place_apply (z) : M.place g d b z = swapConj b (M.c+d*g z) := by cases b <;> rfl

def atRoot := IsometryEquiv.addLeft (-(M.c:ℂ))
theorem atRoot_apply (z) : M.atRoot z=z-M.c := by
  change -(M.c:ℂ)+z=_
  ring

theorem id_site : M.place M.atRoot 1 false = IsometryEquiv.refl ℂ := by
  ext z : 1
  simp [M.place_apply,M.atRoot_apply];rfl

def slide (d r : Circle) (b : Bool) := if b then d*r else d/r

theorem slide_ok (r : Circle) (z : ℂ) :
    (r:ℂ)*sample g (slide d r b) b z=swapConj b (d*g z) := by
  rw [sample_apply]
  cases b
  · simp only [slide,Bool.false_eq_true,ite_false,swapConj_false,Circle.coe_div,
      ←mul_assoc,mul_div_cancel₀ _ (Circle.coe_ne_zero _)]
  simp only [slide,ite_true,swapConj_true,Circle.coe_mul,map_mul,
    ←inv_eq_conj (Circle.norm_coe r),← mul_assoc]
  rw [mul_comm (r:ℂ),mul_assoc _ (r:ℂ),mul_inv_cancel₀ (Circle.coe_ne_zero _),mul_one]

theorem to_other :
    (M.place g d b).trans (M.L.f 1).symm=(M.place g d (!b)).trans (M.L.f 0).symm := by
  ext z : 1
  rw [IsometryEquiv.trans_apply,eq_comm,IsometryEquiv.eq_symm_apply,M.paired,
    IsometryEquiv.trans_apply,IsometryEquiv.apply_symm_apply,place_apply,place_apply]
  cases b <;> simp

theorem to_left :
    (M.place g d b).trans (M.L.f 2).symm=sample g (slide d M.a b) b := by
  ext z : 1
  rw [IsometryEquiv.trans_apply,eq_comm,IsometryEquiv.eq_symm_apply,M.left,slide_ok,place_apply]
  cases b <;> simp

theorem to_right :
    (M.place g d b).trans (M.L.f 3).symm=sample g (slide d M.b b) b := by
  ext z : 1
  rw [IsometryEquiv.trans_apply,eq_comm,IsometryEquiv.eq_symm_apply,M.right,slide_ok,place_apply]
  cases b <;> simp

theorem to_third :
    (M.place g d b).trans (M.L.f 4).symm=sample g d (b ^^ M.rev) := by
  ext z : 1
  rw [IsometryEquiv.trans_apply,eq_comm,IsometryEquiv.eq_symm_apply,M.third,
    sample_apply,place_apply]
  cases b <;> cases M.rev <;> simp

def q (g : Iso) (d : Circle) (b : Bool) := (present w (sample g d b)).toNat
def outsider (g : Iso) (d : Circle) (b : Bool) :=
  (present w ((M.place g d b).trans (M.L.f 0).symm)).toNat
def lamp (g : Iso) (d : Circle) := (inside w (M.place g d false)).toNat

theorem law :
    M.q w g (slide d M.a b) b + M.q w g (slide d M.b b) b + M.q w g d (b ^^ M.rev) +
       M.outsider w g d false + M.outsider w g d true = M.lamp w g d := by
  have hp : inside w (M.place g d b) = inside w (M.place g d false) := by
    simp only [inside,place,w.symm _ _ (mirror_map _)]
  have eq := total w (M.place g d b)
  rw [hp] at eq
  simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero] at eq
  change M.outsider w g d b +
    ((present w ((M.place g d b).trans (M.L.f 1).symm)).toNat +
    ((present w ((M.place g d b).trans (M.L.f 2).symm)).toNat +
    ((present w ((M.place g d b).trans (M.L.f 3).symm)).toNat +
     (present w ((M.place g d b).trans (M.L.f 4).symm)).toNat))) = M.lamp w g d at eq
  rw [M.to_other,M.to_left,M.to_right,M.to_third] at eq
  cases b <;> simp only [q,outsider,Bool.not_false,Bool.not_true] at eq ⊢ <;> omega

end Hepta.Mirror.Hub

