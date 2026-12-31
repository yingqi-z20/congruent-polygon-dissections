module

public import Rounding.PatternPathLink
public import Rounding.ViewBall

@[expose] public section

/-! Identity on the underlying labels and offsets induces equivalences of the finite balls
and of their induced edge sets. Only bounded path tests are needed. -/

noncomputable section
namespace Rounding.Pattern
open scoped Classical

variable {Γ : AddSubgroup ℂ} {I S T : Type} [Fintype I]
    {d B n m : ℕ} {z z' : ℂ} {P : Pattern Γ I S T}

namespace Agree
variable (h : P.Agree z z' n)
    (A : Atlas (P.graph z) d B) (A' : Atlas (P.graph z') d B)
    (ha : ∀ x y k, A.ρ x y ≤ k ↔ (P.graph z).Link x y k)
    (ha' : ∀ x y k, A'.ρ x y ≤ k ↔ (P.graph z').Link x y k)
    {x : P.V z} {x' : P.V z'} (hx : x.val = x'.val) (h₀ : x.val.2 = 0)

def sendVert (u : A.ball x n) : A'.ball x' n := by
  have hu := (ha x u.val n).mp u.property
  have hm := link_steps_of_zero h₀ hu
  let u' : P.V z' := ⟨u.val.val,(h.layer _ hm _).mp u.val.property⟩
  exact ⟨u',(ha' x' u' n).mpr ((h.rooted hx (y := u.val) rfl h₀).mp hu)⟩

def sendEdge (e : A.induced x n) : A'.induced x' n := by
  have hs := (ha x ((P.graph z).src e.val) n).mp e.property.1
  have ht := (ha x ((P.graph z).dst e.val) n).mp e.property.2
  have hm := link_steps_of_zero h₀ hs
  let e' : P.E z' := ⟨e.val.val,(h.legal _ hm _).mp e.val.property⟩
  refine ⟨e',?_,?_⟩
  · exact (ha' x' ((P.graph z').src e') n).mpr
      ((h.rooted hx (y := (P.graph z).src e.val) rfl h₀).mp hs)
  · exact (ha' x' ((P.graph z').dst e') n).mpr
      ((h.rooted hx (y := (P.graph z).dst e.val) rfl h₀).mp ht)

def vert : A.ball x n ≃ A'.ball x' n where
  toFun := h.sendVert A A' ha ha' hx h₀
  invFun := h.symm.sendVert A' A ha' ha hx.symm (by rwa [← hx])
  left_inv _ := rfl
  right_inv _ := rfl

def edge : A.induced x n ≃ A'.induced x' n where
  toFun := h.sendEdge A A' ha ha' hx h₀
  invFun := h.symm.sendEdge A' A ha' ha hx.symm (by rwa [← hx])
  left_inv _ := rfl
  right_inv _ := rfl

@[simp] theorem vert_val (u : A.ball x n) :
    (h.vert A A' ha ha' hx h₀ u).val.val = u.val.val := rfl

@[simp] theorem edge_val (e : A.induced x n) :
    (h.edge A A' ha ha' hx h₀ e).val.val = e.val.val := rfl

theorem tests (hbig : P.Agree z z' (n+m)) (u v : A.ball x n) :
    A.ρ u.val v.val ≤ m ↔
      A'.ρ (h.vert A A' ha ha' hx h₀ u).val (h.vert A A' ha ha' hx h₀ v).val ≤ m := by
  rw [ha,ha']
  exact hbig.link_iff rfl rfl (link_steps_of_zero h₀ ((ha x u.val n).mp u.property))

end Agree
end Rounding.Pattern
