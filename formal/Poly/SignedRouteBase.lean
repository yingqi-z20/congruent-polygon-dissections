module

public import Poly.SignedFlowWalk

@[expose] public section

/-! Short path inputs to the construction of the representative map.
All walks here are genuine signed walks on the original layered graph. -/

noncomputable section
namespace Poly.Signed.Flow.Graph
open Set Hepta Complex

variable {n p q : ℕ} [NeZero p] [NeZero q]

def Safe (G : Graph n p q) (ρ : ℝ) : Prop :=
  ∀ x : ℂ, ‖x‖ ≤ 10*ρ → ∀ i, G.legal i x

def Access (G : Graph n p q) (ρ : ℝ) (L : ℕ) : Prop :=
  ∀ x c, x ∈ G.area c → ∃ (y : ℂ) (d : Fin p) (l : ℕ),
    ‖y‖ ≤ ρ ∧ l ≤ L ∧ G.Walk {0} l (x,c) (y,.inl d)

def localMove (G : Graph n p q) (ρ : ℝ) (d : ℂ) : Prop :=
  ‖d‖ ≤ ρ/100 ∧ ∀ x : ℂ, ‖x‖ ≤ 6*ρ →
    ∃ l ≤ 6, G.Walk {0} l (x,.inl 0) (x+d,.inl 0)

def basis (t : ℝ) (h : ℕ) := (t:ℂ)*(1-root h)

structure Small (G : Graph n p q) (ρ t : ℝ) (h : ℕ) : Prop where
  first : G.localMove ρ (basis t h)
  second : G.localMove ρ (I*basis t h)
  word : ∀ i, ∃ w : List ℂ, w.length ≤ h ∧ (∀ d ∈ w, G.localMove ρ d) ∧ w.sum = G.step i
  switch : ∀ x : ℂ, ‖x‖ ≤ ρ → ∀ c : Fin p, ∃ (y : ℂ) (l : ℕ),
    ‖y‖ ≤ 2*ρ ∧ l ≤ 2 ∧ G.Walk {0} l (x,.inl c) (y,.inl 0)

end Poly.Signed.Flow.Graph
