module

public import Poly.TriAxisMotion
public import Poly.DiameterSum

@[expose] public section

/-!
A line is marked by a point and an oriented unit tangent. Integer
endpoint jumps can be tested against arbitrary weights on such marks.
Under an indirect motion all signs change at once. Consequently, if a
body consists of two congruent parts, every weight invariant under
the relative motion has even total. No regularity is needed of a weight.
-/
noncomputable section
namespace Poly.HalfOdd
open Hepta Set Complex Function
open scoped ComplexConjugate Classical

abbrev Weight := ℂ → ℂ → ℤ
abbrev lin (g : Iso) := g.toRealLinearIsometryEquiv

def Invariant (g : Iso) (W : Weight) : Prop :=
  ∀ z d, W (g z) (lin g d) = W z d

theorem iso_move (g : Iso) (z u : ℂ) : g (z+u) = g z + lin g u := by
  have h := map_add (lin g) z u
  simp only [lin, IsometryEquiv.toRealLinearIsometryEquiv_apply] at h ⊢
  rw [← sub_add_cancel (g (z+u)) (g 0),h]
  abel

theorem lin_mul (g h : Iso) (d : ℂ) : lin (g*h) d = lin g (lin h d) := by
  rw [show lin (g*h) d = g (h d) - g (h 0) from
    (g*h).toRealLinearIsometryEquiv_apply d,show h d = h 0 + lin h d by
      rw [← iso_move,zero_add],iso_move,add_sub_cancel_left]

theorem lin_one (d : ℂ) : lin 1 d = d := by
  rw [lin,IsometryEquiv.toRealLinearIsometryEquiv_apply]
  exact sub_zero d

def direction (g : Iso) : Circle ≃ Circle where
  toFun d := ⟨lin g d,by
    change lin g d ∈ Metric.sphere (0:ℂ) 1
    rw [Metric.mem_sphere,dist_zero_right,LinearIsometryEquiv.norm_map,Circle.norm_coe]⟩
  invFun d := ⟨(lin g).symm d,by
    change (lin g).symm d ∈ Metric.sphere (0:ℂ) 1
    rw [Metric.mem_sphere,dist_zero_right,LinearIsometryEquiv.norm_map,Circle.norm_coe]⟩
  left_inv d := Circle.ext ((lin g).symm_apply_apply d)
  right_inv d := Circle.ext ((lin g).apply_symm_apply d)

private theorem tip_sign (g : Iso) (P : Set ℂ) :
    (∀ z d, tip (g '' P) (g z) (lin g d) = tip P z d) ∨
    (∀ z d, tip (g '' P) (g z) (lin g d) = -tip P z d) := by
  obtain ⟨x,b,hx⟩ := iso_form g
  have he : g '' P = shift (g 0) (turn x (reflect b P)) := by
    cases b <;> simp only [reflect,Bool.false_eq_true,ite_false,ite_true,
      shift,turn,Hepta.flip,image_image] <;> exact congrArg (fun f => f '' P) (funext hx)
  have hl (d) : lin g d = x * (if b then conj d else d) := by
    rw [lin,IsometryEquiv.toRealLinearIsometryEquiv_apply,hx d,add_sub_cancel_left]
  have hi (z d) : tip (g '' P) (g z) (lin g d) =
      tip (reflect b P) (if b then conj z else z) (if b then conj d else d) := by
    rw [he,hx z,hl,tip_shift,add_sub_cancel_left,tip_turn,
      mul_div_cancel_left₀ _ (Circle.coe_ne_zero x),mul_div_cancel_left₀ _ (Circle.coe_ne_zero x)]
  cases b
  · exact Or.inl hi
  · exact Or.inr fun z d => (hi z d).trans (by simp [reflect,TriAxis.tip_flip])

def atDir (W : Weight) (P : Set ℂ) (d : ℂ) := ∑ᶠ z, tip P z d • W z d

def score (W : Weight) (P : Set ℂ) := ∑ᶠ d : Circle, atDir W P d

variable {W : Weight} {P U : Set ℂ} {g : Iso}

private theorem atDir_finite (hp : Region P) (W : Weight) :
    HasFiniteSupport (fun d : Circle => atDir W P d) := by
  apply (tip_finite_angle hp (one_ne_zero : (1:ℂ) ≠ 0)).subset
  intro d hd he
  apply hd
  have h (z : ℂ) : tip P z d = 0 := by simpa using congrFun he z
  simp only [atDir,h,zero_smul,finsum_zero]

theorem score_sum {ι : Type*} [Fintype ι] {A : ι → Set ℂ} (ht : Tiling U A)
    (ha : ∀ i, Region (A i)) (W : Weight) : score W U = ∑ i, score W (A i) := by
  unfold score
  rw [← finsum_sum_comm _ (fun d : Circle => fun i => atDir W (A i) d)
    (fun i _ => atDir_finite (ha i) W)]
  apply finsum_congr
  intro d
  unfold atDir
  rw [← finsum_sum_comm _ (fun z i => tip (A i) z d • W z d)
    (fun i _ => ((ha i).finite_tip (Circle.coe_ne_zero d)).smul_left _)]
  exact finsum_congr fun z => by
    rw [← Finset.sum_smul,sum_tip A ha ht.apart ht.cover z (Circle.coe_ne_zero d)]

theorem score_motion (hw : Invariant g W) (P : Set ℂ) :
    score W (g '' P) = score W P ∨ score W (g '' P) = -score W P := by
  unfold score
  rw [← finsum_comp_equiv (direction g)]
  rcases tip_sign g P with h|h
  · left
    apply finsum_congr
    intro d
    change atDir W (g '' P) (lin g d) = _
    unfold atDir
    rw [← finsum_comp_equiv g.toEquiv]
    exact finsum_congr fun z => by change tip (g '' P) (g z) _ • W (g z) _ = _; rw [h,hw]
  · right
    rw [← finsum_neg_distrib]
    apply finsum_congr
    intro d
    change atDir W (g '' P) (lin g d) = _
    unfold atDir
    rw [← finsum_comp_equiv g.toEquiv,← finsum_neg_distrib]
    exact finsum_congr fun z => by change tip (g '' P) (g z) _ • W (g z) _ = _; rw [h,hw,neg_smul]

structure Bisects (U P : Set ℂ) (g : Iso) : Prop where
  region : Region P
  cover : P ∪ g '' P = U
  apart : Disjoint (interior P) (interior (g '' P))

theorem Bisects.even (h : Bisects U P g) (hw : Invariant g W) : Even (score W U) := by
  let A : Bool → Set ℂ := fun b => if b then g '' P else P
  have ht : Tiling U A := by
    constructor
    · ext z
      rw [← h.cover]
      simp [A]
    · rintro (_|_) (_|_) he
      · exact (he rfl).elim
      · exact h.apart
      · exact h.apart.symm
      · exact (he rfl).elim
  have hp : ∀ b, Region (A b) := by rintro (_|_); exact h.region; exact h.region.image g
  rw [score_sum ht hp,Fintype.sum_bool]
  change Even (score W (g '' P) + score W P)
  rcases score_motion hw P with e|e
  · exact ⟨score W P,by rw [e]⟩
  · rw [e,neg_add_cancel]
    exact ⟨0,by simp⟩

end Poly.HalfOdd
