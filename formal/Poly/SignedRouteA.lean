module

public import Poly.SignedRouteAStep

@[expose] public section

/-! The representative, folding walks and unit walks of §1 of
families/环面流.md, assembled from Access and Small. All choices of n
share the same bound once ρ, t, h and L have been fixed. -/

noncomputable section
namespace Poly.Signed.Flow.Graph.Square
open Set Hepta Complex

variable {n p q L h : ℕ} [NeZero p] [NeZero q] {G : Graph n p q} {ρ t : ℝ}

/-- The uncorrected entry path uses Access, a layer change and a square
fold. Correct the entry displacement by reversing its projected walk. -/
def entryCost (ρ t : ℝ) (h L : ℕ) :=
  (L+2+foldCost ρ (basis t h)) + (L+2)*unitCost ρ t h

theorem entry (hρ : 0 < ρ) (ht : 0 < t) (hh : 1 < h)
    (hc : G.Access ρ L) (hs : G.Small ρ t h) (x : ℂ) (c : Layer p q)
    (hx : x ∈ G.area c) :
    ∃ l ≤ entryCost ρ t h L, G.Walk {0} l (x,c) (rep (basis t h) x,.inl 0) := by
  obtain ⟨y,d,j,hy,hj,h₁⟩ := hc x c hx
  obtain ⟨z,k,hz,hk,h₂⟩ := hs.switch y hy d
  have h₃ := h₁.append h₂
  have h₄ := fold hρ (basis_ne ht hh) hs.first hs.second hz
  have h₅ := (project_walk (unit_step hρ ht hh hs) h₃).symm
  obtain ⟨a,ha,h₆⟩ := h₄.append h₅
  refine ⟨_,?_,h₃.append h₆⟩
  unfold entryCost
  have hb := Nat.mul_le_mul_right (unitCost ρ t h) (Nat.add_le_add hj hk)
  omega

def routeCost (ρ t : ℝ) (h L : ℕ) := max (entryCost ρ t h L) (unitCost ρ t h)

/-- A single representative function handles all physical coordinates,
including those in the auxiliary plane and on the boundary. -/
def routes (hρ : 0 < ρ) (ht : 0 < t) (hh : 1 < h) (hf : G.Safe ρ)
    (hc : G.Access ρ L) (hs : G.Small ρ t h) : G.Routes (routeCost ρ t h L) where
  rep := rep (basis t h)
  inside := by
    intro x
    have hv := rep_norm (basis t h) x
    exact (hf _ (by linarith [hs.first.1]) ⟨0,lt_of_lt_of_le (by decide) G.hn⟩).1
  fold := by
    intro x c hx
    obtain ⟨l,hl,hw⟩ := entry hρ ht hh hc hs x c hx
    exact ⟨l,hl.trans (le_max_left _ _),hw⟩
  step := fun x i => (unit_step hρ ht hh hs x i).mono (le_max_right _ _)

end Poly.Signed.Flow.Graph.Square
