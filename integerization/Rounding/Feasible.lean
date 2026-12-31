module

public import Rounding.FeasibleInteger
public import Rounding.FeasibleRepair

@[expose] public section

/-! Finite-window integral feasibility and real repair from §2 of
families/整数化.md. The integer target and the repaired real flow agree
with the given boundary data outside the window. -/

noncomputable section
namespace Rounding.Graph
open Routing

variable {V E : Type} (G : Graph V E)

/-- If the total violation is less than one and all interval endpoints
and the initial flow are integral, there is a feasible integer target.
The real flow can be repaired pointwise within the original error
budget. Both preserve the divergence prescribed by f on the window. -/
theorem feasible (s : Finset E) (f lo hi g : E → ℝ) {η : ℝ}
    (hf : IsIntOn s f) (hl : IsIntOn s lo) (hh : IsIntOn s hi)
    (hbox : ∀ e ∈ s, lo e ≤ hi e) (hbal : G.Bal s (g-f))
    (herr : (∑ e ∈ s, (max (lo e - g e) 0 + max (g e - hi e) 0)) ≤ η)
    (hη : η < 1) :
    (∃ F : E → ℝ, IsIntOn s F ∧ G.Bal s (F-f) ∧
      (∀ e ∈ s, lo e ≤ F e ∧ F e ≤ hi e) ∧ ∀ e ∉ s, F e = f e) ∧
    (∃ g₀ : E → ℝ, G.Bal s (g₀-f) ∧
      (∀ e ∈ s, lo e ≤ g₀ e ∧ g₀ e ≤ hi e) ∧
      (∀ e ∈ s, |g₀ e - g e| ≤ η) ∧ ∀ e ∉ s, g₀ e = g e) := by
  obtain ⟨F,hI,hF,hboxF,hout⟩ :=
    integer_feasible hf hl hh hbox hbal (herr.trans_lt hη)
  obtain ⟨w,hw,hboxw,hd,hout'⟩ := repair hF hboxF hbal
  exact ⟨⟨F,hI,hF,hboxF,hout⟩,w,hw,hboxw,fun e he => (hd e he).trans herr,hout'⟩

end Rounding.Graph
