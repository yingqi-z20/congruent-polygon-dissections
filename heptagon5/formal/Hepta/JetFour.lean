module
public import Hepta.PickFour

@[expose] public section
noncomputable section
namespace Hepta.Diagram
open Jet
variable {g : Fin 5 → Placement} {m : ℕ} (D : Diagram g m)

abbrev Signal := ℕ → Duo

/-- Index the coefficient of degree n and frequency n+j by j. Thus the
input indices of a degree-k transition are j,j+2,...,j+2k. -/
def d1 (j) (u : Signal) := (D.panel j 1 0).act (u j) + (D.panel (j+2) 0 1).act (u (j+2))
def d2 (j) (u : Signal) :=
  (2:ℂ)⁻¹ • (D.panel j 2 0).act (u j) + (D.panel (j+2) 1 1).act (u (j+2)) +
    (2:ℂ)⁻¹ • (D.panel (j+4) 0 2).act (u (j+4))
def d3 (j) (u : Signal) :=
  (6:ℂ)⁻¹ • (D.panel j 3 0).act (u j) + (2:ℂ)⁻¹ • (D.panel (j+2) 2 1).act (u (j+2)) +
  (2:ℂ)⁻¹ • (D.panel (j+4) 1 2).act (u (j+4)) + (6:ℂ)⁻¹ • (D.panel (j+6) 0 3).act (u (j+6))
def d4 (j) (u : Signal) :=
  (24:ℂ)⁻¹ • (D.panel j 4 0).act (u j) + (6:ℂ)⁻¹ • (D.panel (j+2) 3 1).act (u (j+2)) +
  (4:ℂ)⁻¹ • (D.panel (j+4) 2 2).act (u (j+4)) + (6:ℂ)⁻¹ • (D.panel (j+6) 1 3).act (u (j+6)) +
  (24:ℂ)⁻¹ • (D.panel (j+8) 0 4).act (u (j+8))

structure Four (u w y a b : Signal) : Prop where
  one : ∀ j, (D.base (j+1)).act (w (j+1)) + D.d1 j u = 0
  two : ∀ j, (D.base (j+2)).act (y (j+2)) + D.d1 (j+1) w + D.d2 j u = 0
  three : ∀ j, (D.base (j+3)).act (a (j+3)) + D.d1 (j+2) y + D.d2 (j+1) w + D.d3 j u = 0
  four : ∀ j, (D.base (j+4)).act (b (j+4)) + D.d1 (j+3) a + D.d2 (j+2) y +
    D.d3 (j+1) w + D.d4 j u = 0

theorem fourier [NeZero m] {f : Profile m} (h : f ∈ D.stable both) (ha : D.axis = 1) :
    ∃ w y a b, D.Four (fun j => pick j f) w y a b := by
  obtain ⟨s,t,r,l,h₁,h₂,h₃,h₄⟩ := D.four_coeff h
  refine ⟨fun j => pick j s,fun j => pick j t,fun j => pick j r,fun j => pick j l,?_,?_,?_,?_⟩
  · intro j
    have e := congrArg (pick (j+1)) h₁
    rw [map_add,pick_angular,pick_derivative,map_zero] at e
    simp only [D.as_panel ha] at e
    exact e
  · intro j
    have e := congrArg (pick (j+2)) h₂
    rw [map_add,map_add,pick_angular,pick_derivative (j:=j+1),pick_quad,map_zero] at e
    simp only [D.as_panel ha] at e
    exact e
  · intro j
    have e := congrArg (pick (j+3)) h₃
    rw [map_add,map_add,map_add,pick_angular,pick_derivative (j:=j+2),
      pick_quad (j:=j+1),pick_cube,map_zero] at e
    simp only [D.as_panel ha] at e
    exact e
  · intro j
    have e := congrArg (pick (j+4)) h₄
    rw [map_add,map_add,map_add,map_add,pick_angular,pick_derivative (j:=j+3),
      pick_quad (j:=j+2),pick_cube (j:=j+1),pick_quart,map_zero] at e
    simp only [D.as_panel ha] at e
    exact e

end Hepta.Diagram

