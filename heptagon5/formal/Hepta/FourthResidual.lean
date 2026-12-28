module
public import Hepta.JetFour
public import Hepta.Relay

@[expose] public section
noncomputable section
namespace Hepta.Jet.Panel
open Classical
variable (M : Panel)

/-- At a singular block choose the second column as pivot. -/
def solve (v : Duo) : Duo :=
  if M.det = 0 then duo 0 (v false / M.b) else M.inv v

theorem solved {v u} (h : M.act v + u = 0) (hd : M.det ≠ 0) : v = -M.solve u := by
  rw [solve,ite_eq_right hd]
  exact M.recover hd h

theorem loose {v u} (h : M.act v + u = 0) (hd : M.det = 0) (hb : M.b ≠ 0) :
    v - -M.solve u = (v false/M.b) • M.R := by
  have e := congrFun h false
  rw [Pi.add_apply,act_false,Pi.zero_apply] at e
  funext b
  cases b
  · simp [solve,hd,R,div_mul_cancel₀ _ hb]
  simp [solve,hd,R]
  field_simp
  linear_combination e
end Hepta.Jet.Panel

namespace Hepta.Diagram
open Jet
variable {g : Fin 5 → Placement} {m : ℕ} (D : Diagram g m)

/-- The subtractions here are always used at frequencies at least as
large as the degree. All four functions are indexed by output frequency. -/
def approx1 (u : Signal) (k : ℕ) := -(D.base k).inv (D.d1 (k-1) u)
def approx2 (u : Signal) (k : ℕ) := -(D.base k).solve
  (D.d1 (k-1) (D.approx1 u) + D.d2 (k-2) u)
def approx3 (u : Signal) (k : ℕ) := -(D.base k).inv
  (D.d1 (k-1) (D.approx2 u) + D.d2 (k-2) (D.approx1 u) + D.d3 (k-3) u)
def fourth (u : Signal) (k : ℕ) := (D.base k).left
  (D.d1 (k-1) (D.approx3 u) + D.d2 (k-2) (D.approx2 u) +
   D.d3 (k-3) (D.approx1 u) + D.d4 (k-4) u)

namespace Four
variable {D} {u w y a b : Signal} (h : D.Four u w y a b)
include h

theorem first {j} (h₁ : (D.base (j+1)).det ≠ 0) :
    w (j+1) = D.approx1 u (j+1) := by
  rw [approx1,Nat.add_sub_cancel]
  exact Panel.recover _ h₁ (h.one j)

theorem two_rhs {j} (h₁ : (D.base (j+1)).det ≠ 0) (h₃ : (D.base (j+3)).det ≠ 0) :
    (D.base (j+2)).act (y (j+2)) +
    (D.d1 (j+1) (D.approx1 u) + D.d2 j u) = 0 := by
  have ht := h.two j
  rw [add_assoc,d1,h.first h₁,h.first (j:=j+2) h₃] at ht
  exact ht

theorem second_fixed {j} (h₁ : (D.base (j+1)).det ≠ 0)
    (h₂ : (D.base (j+2)).det ≠ 0) (h₃ : (D.base (j+3)).det ≠ 0) :
    y (j+2) - D.approx2 u (j+2) = 0 := by
  rw [sub_eq_zero,approx2,Nat.add_sub_cancel,show j+2-1=j+1 by omega]
  exact Panel.solved _ (h.two_rhs h₁ h₃) h₂

theorem second_free {j} (h₁ : (D.base (j+1)).det ≠ 0)
    (h₂ : (D.base (j+2)).det = 0) (h₃ : (D.base (j+3)).det ≠ 0)
    (hb : (D.base (j+2)).b ≠ 0) :
    y (j+2) - D.approx2 u (j+2) = (y (j+2) false/(D.base (j+2)).b) • (D.base (j+2)).R := by
  rw [approx2,Nat.add_sub_cancel,show j+2-1=j+1 by omega]
  exact Panel.loose _ (h.two_rhs h₁ h₃) h₂ hb

theorem third_diff {j} (h₁ : (D.base (j+1)).det ≠ 0)
    (h₃ : (D.base (j+3)).det ≠ 0) (h₅ : (D.base (j+5)).det ≠ 0) :
    a (j+3) - D.approx3 u (j+3) =
      D.hop (j+2) (y (j+2) - D.approx2 u (j+2)) (y (j+4) - D.approx2 u (j+4)) := by
  have ht := h.three j
  rw [add_assoc,add_assoc,d2,h.first h₁,h.first (j:=j+2) h₃,h.first (j:=j+4) h₅] at ht
  rw [Panel.recover _ h₃ ht,approx3,Nat.add_sub_cancel,show j+3-2=j+1 by omega,
    show j+3-1=j+2 by omega,hop]
  simp only [d1,d2,map_add,map_sub]
  abel

theorem last {j} (h₁ : (D.base (j+1)).det ≠ 0)
    (h₃ : (D.base (j+3)).det ≠ 0) (h₄ : (D.base (j+4)).det = 0)
    (h₅ : (D.base (j+5)).det ≠ 0) (h₇ : (D.base (j+7)).det ≠ 0) :
    D.fourth u (j+4) +
      D.skip (j+2) (y (j+2) - D.approx2 u (j+2)) (y (j+4) - D.approx2 u (j+4))
        (y (j+6) - D.approx2 u (j+6)) = 0 := by
  have ht := h.four j
  rw [add_assoc,add_assoc,add_assoc,d3,h.first h₁,h.first (j:=j+2) h₃,
    h.first (j:=j+4) h₅,h.first (j:=j+6) h₇] at ht
  have he := congrArg (D.base (j+4)).left ht
  rw [map_add,Panel.cancel _ h₄,zero_add,map_zero] at he
  rw [fourth,Nat.add_sub_cancel,show j+4-1=j+3 by omega,show j+4-2=j+2 by omega,
    show j+4-3=j+1 by omega,skip,← h.third_diff h₁ h₃ h₅,← h.third_diff (j:=j+2) h₃ h₅ h₇,
    ← map_add]
  apply Eq.trans _ he
  congr 1
  simp only [d1,d2,d3,map_sub,smul_sub]
  abel

end Four
end Hepta.Diagram

