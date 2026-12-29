module
public import Hepta.Orbit

@[expose] public section
noncomputable section
namespace Hepta
open Function Finset Complex
open scoped ComplexConjugate

def signTerm {R : Type*} [Neg R] (b : Bool) (x : R) := if b then -x else x

def swapConj (b : Bool) (t : ℂ) := if b then conj t else t
def swapInv (b : Bool) (u : Circle) := if b then u⁻¹ else u
@[simp] theorem swapConj_false (z : ℂ) : swapConj false z = z := rfl
@[simp] theorem swapConj_true (z : ℂ) : swapConj true z = conj z := rfl
@[simp] theorem swapInv_false (z : Circle) : swapInv false z = z := rfl
@[simp] theorem swapInv_true (z : Circle) : swapInv true z = z⁻¹ := rfl

/-- Postcompose each reversing placement with conjugation. -/
def Placement.alignedU (a : Placement) := swapInv a.rev a.u
def Placement.alignedT (a : Placement) := swapConj a.rev a.t

namespace Mirror
def one : Placement := ⟨false,1,0⟩
def flip : Placement := ⟨true,1,0⟩

def pack (q : Fin 3 → Placement) : Fin 5 → Placement :=
  Fin.cons one (Fin.cons flip q)

@[simp] theorem pack_zero (q) : pack q 0 = one := rfl
@[simp] theorem pack_one (q) : pack q 1 = flip := rfl
@[simp] theorem pack_more (q) (i : Fin 3) : pack q i.succ.succ = q i := by
  simp [pack]

theorem pack_sum {A : Type*} [AddCommMonoid A] (f : Placement → A) (q : Fin 3 → Placement) :
    ∑ i : Fin 5, f (pack q i) = f one + (f flip + ∑ i : Fin 3, f (q i)) := by
  rw [Fin.sum_univ_succ,Fin.sum_univ_succ]
  simp [pack]

def prev (b : Bool) (a : Placement) (y : Circle) : Circle :=
  y / swapInv b a.alignedU
def shiftAt (b : Bool) (a : Placement) (y : Circle) :=
  (prev b a y:ℂ) * swapConj b a.alignedT

def value (a : Placement) (w : View → Mass) (v : View) :=
  X (a.vec (a.perm.symm v)) * w (a.perm.symm v)

def term (a : Placement) (w : Circle → Mass) (b : Bool) (y : Circle) :=
  signTerm a.rev (X (shiftAt b a y) * w (prev b a y))

def component {A : Type*} (w : View → A) (b : Bool) (y : Circle) := w (b,y)

variable {q : Fin 3 → Placement} {w : View → Mass}

theorem back (a : Placement) (b : Bool) (y : Circle) :
    a.perm.symm (b,y) = (if a.rev then !b else b,prev b a y) := by
  apply a.perm.injective
  rw [Equiv.apply_symm_apply]
  rcases a with ⟨_|_,u,t⟩ <;> cases b <;>
    simp [Placement.perm,follow,Equiv.prodShear,prev,Placement.alignedU,swapInv,div_eq_mul_inv]

theorem value_of (ha : ∀ y : Circle, w (false,y) + w (true,y) = 0) (a : Placement)
    (b : Bool) (y : Circle) : value a w (b,y) = term a (component w b) b y := by
  have eh (x) : w (true,x) = -w (false,x) := eq_neg_of_add_eq_zero_right (ha x)
  rw [value,back]
  rcases a with ⟨_|_,u,t⟩ <;> cases b <;>
    simp [term,signTerm,shiftAt,Placement.vec,vect,Placement.alignedT,swapConj,component,eh]

theorem remove_pair (hd : Orbit.dual (pack q) w)
    (ha : ∀ y : Circle, w (false,y) + w (true,y) = 0) (b : Bool) (y : Circle) :
    ∑ i, term (q i) (component w b) b y = 0 := by
  have h : ∑ i, value (pack q i) w (b,y) = 0 := hd.step (b,y)
  rw [pack_sum (fun a => value a w (b,y))] at h
  have e : value one w (b,y) + value flip w (b,y) = 0 := by
    cases b <;>
      simp [value,back,one,flip,Placement.vec,prev,Placement.alignedU,swapInv,ha,add_comm]
  rw [← add_assoc,e,zero_add] at h
  simpa only [value_of ha] using h

def Signed (q : Fin 3 → Placement) (w : Circle → Mass) :=
  ∀ (b : Bool) (y : Circle), ∑ i, term (q i) w b y = 0

theorem of_layout {L : Layout 7} {m : ℕ} (h : L.realizes (pack q))
    (hm : 0 < m) (h7 : ¬7 ∣ m) (hu : ∀ i, (q i).u ^ m = 1) :
    ∃ (x : Circle) (W : Circle → Mass), HasFiniteSupport W ∧ W ≠ 0 ∧ (∀ y, W y ≠ 0 → y ^ m = x ^ m) ∧ Signed q W := by
  have hu' (i) : (pack q i).u ^ m = 1 := by
    refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun k => ?_) j) i
    · exact one_pow _
    · exact one_pow _
    · rw [pack_more, hu]
  obtain ⟨x,w,hw,hs⟩ := Orbit.left_on_level h hm hu'
  have ha := Orbit.antisym h hw h7 hs
  refine ⟨x,component w false,?_,?_,(fun y => hs (false,y)),?_⟩
  · exact HasFiniteSupport.comp_of_injective (f := w) (g := fun z => (false,z))
      (fun _ _ e => congrArg Prod.snd e) hw.finite
  · intro e
    apply hw.live
    have hz (y) : w (false,y) = 0 := congrFun e y
    funext ⟨b,y⟩
    cases b
    · exact hz y
    · simpa [hz] using ha y
  · intro b y
    cases b
    · exact remove_pair hw ha false y
    · have he (i) : term (q i) (component w true) true y =
          -term (q i) (component w false) true y := by
        have eh (z) : w (true,z) = -w (false,z) := eq_neg_of_add_eq_zero_right (ha z)
        simp only [term,signTerm,component,eh,mul_neg]
        split <;> rfl
      have e := remove_pair hw ha true y
      simpa only [he,sum_neg_distrib,neg_eq_zero] using e

end Mirror
end Hepta
