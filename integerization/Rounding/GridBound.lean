module

public import Rounding.WholeGraph

/-! Single-coordinate formulation of Lemma E. The input bounds are
cardinal inequalities on sets, with no graph metric, lists or labels. -/
@[expose] public section
noncomputable section
namespace Rounding
open Orbit
open scoped Classical
variable {V E : Type} {G : Graph V E} {d B k : ℕ} {M ε : ℝ} {π : V → Grid d}

namespace Graph

/-- One chart per component. Infinite cardinalities cannot satisfy the bounds. -/
structure GridBound (G : Graph V E) (π : V → Grid d) (B : ℕ) : Prop where
  pos : 1 ≤ B
  degree : ∀ v, {e | G.Incident v e}.encard ≤ B
  onto : ∀ c z, ∃ x, Connected G c x ∧ π x = z
  fiber : ∀ c z, {x | Connected G c x ∧ π x = z}.encard ≤ B
  span : ∀ e, π (G.dst e) ∈ box (π (G.src e)) B
  short : ∀ x y, Connected G x y → π y ∈ box (π x) 1 → G.Link x y B

theorem card_le {α : Type} {s : Set α} (h : s.encard ≤ B) :
    (Set.finite_of_encard_le_coe h).toFinset.card ≤ B := by
  exact ENat.natCast_le_natCast.mp ((Set.finite_of_encard_le_coe h).encard_eq_coe_toFinset_card.ge.trans h)

/-- Recentring one chart at each root keeps all four bounds. -/
def GridBound.coordinates (h : G.GridBound π B) : Coordinates G d B where
  pos := h.pos
  π c x := π x - π c
  origin c := sub_self _
  onto c z := by
    obtain ⟨x,hx,he⟩ := h.onto c (z+π c)
    exact ⟨x,hx,sub_eq_iff_eq_add.mpr he⟩
  span _ e _ := by
    simpa only [mem_box,Pi.sub_apply,sub_sub_sub_cancel_right] using h.span e
  short _ x y hx hy hh := h.short x y (hx.symm.trans hy) (by
    simpa only [mem_box,Pi.sub_apply,sub_sub_sub_cancel_right] using hh)
  fiber c z := (Set.finite_of_encard_le_coe (h.fiber c (z+π c))).toFinset
  mem_fiber c z x := by rw [Set.Finite.mem_toFinset,sub_eq_iff_eq_add]; rfl
  fiber_card c z := card_le (h.fiber c (z+π c))
  star v := (Set.finite_of_encard_le_coe (h.degree v)).toFinset
  mem_star v e := Set.Finite.mem_toFinset _
  degree v := card_le (h.degree v)

/-- Outgoing minus incoming, as a finite-support sum over all edges. -/
def divergence (G : Graph V E) (f : E → ℤ) (v : V) : ℤ :=
  ∑ᶠ e, ((if G.src e = v then f e else 0) - (if G.dst e = v then f e else 0))

theorem divergence_eq (X : Coordinates G d B) (f : E → ℤ) : G.divergence f = X.div f := by
  funext v
  unfold divergence
  rw [finsum_eq_sum_of_support_subset _ (s := X.star v)]
  · simp only [Coordinates.div,mul_sub,mul_ite,mul_one,mul_zero]
  · intro e he
    apply (X.mem_star v e).mpr
    by_contra! hh
    exact he (by simp [hh.1,hh.2])

/-- The existential conclusion on the original directed multigraph.
The stronger uniform lookup statement is `lemma_E_global`. -/
theorem GridBound.integerize (h : G.GridBound π B) (hd : 2 ≤ d) (hε : 0 < ε)
    {f : E → ℤ} {g : E → ℝ} (hf : ∀ e, |f e| ≤ (B:ℤ)) (hg : Interior ε g)
    (hz : G.CircuitSum k M ((fun e => (f e:ℝ))-g)) :
    ∃ F : E → ℤ, (∀ e, F e = 0 ∨ F e = 1) ∧ G.divergence F = G.divergence f := by
  obtain ⟨F,hF,he⟩ := h.coordinates.exists_binary hd hε hf hg hz
  exact ⟨F,hF,by rw [divergence_eq h.coordinates,divergence_eq h.coordinates,he]⟩

end Graph
end Rounding
