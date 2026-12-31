module

public import Rounding.Criterion
public import Rounding.PatternPhysicalTiles

@[expose] public section
/-! Two entry points for the unshifted and the layer-shifted formulation.
Inputs always describe the graph in the computational coordinates. -/
noncomputable section
namespace Rounding
open MeasureTheory Set
open scoped Classical
variable {Γ : AddSubgroup ℂ} {I S T H J : Type} [Group H]
    [MulAction H I] [MulAction H S] [MulAction H T]
    {D U : Set ℂ} {P : Pattern Γ I S T} {sym : P.Symmetry H D}
    {d : ℕ} {f w : I → ℂ → ℝ}

namespace Pattern.Symmetry

/-- The common-origin case of the criterion. -/
def linear (P : Pattern Γ I S T) (D : Set ℂ) (g : H →* (ℂ ≃ₗᵢ[ℝ] ℂ))
    (preserve : ∀ h (a : ℂ), a ∈ Γ → g h a ∈ Γ)
    (stable : ∀ h x, g h x ∈ D ↔ x ∈ D)
    (src : ∀ (h : H) i, P.src (h • i) = h • P.src i)
    (dst : ∀ (h : H) i, P.dst (h • i) = h • P.dst i)
    (v : ∀ (h : H) i, (P.v (h • i) : ℂ) = g h (P.v i : ℂ))
    (source : ∀ h s x, x ∈ D → (g h x ∈ P.source (h • s) ↔ x ∈ P.source s))
    (target : ∀ h t x, x ∈ D → (g h x ∈ P.target (h • t) ↔ x ∈ P.target t))
    (legal : ∀ h i x, x ∈ D → (g h x ∈ P.legal (h • i) ↔ x ∈ P.legal i)) :
    P.Symmetry H D where
  g := g
  p := 0
  δ _ _ := 0
  delta := by simp
  preserve := preserve
  stable := stable
  translated := by simpa using fun h (_ : S ⊕ T) x => stable h x
  src := src
  dst := dst
  v := by simp [v]
  source := by simpa using source
  target := by simpa using target
  legal := by simpa using legal

theorem vector_eq (sym : P.Symmetry H D) (i : I) :
    sym.physicalVector i + sym.p (.inl (P.src i)) - sym.p (.inr (P.dst i)) =
      (P.v i:ℂ) := by
  rw [physicalVector,sub_add_cancel,add_sub_cancel_right]

theorem vector_move (sym : P.Symmetry H D) (h : H) (i : I) :
    sym.g h (sym.physicalVector i) = sym.physicalVector (h • i) := by
  have e := sym.v h i
  rw [sym.delta,sym.delta,actTag_inl,actTag_inr] at e
  rw [physicalVector,physicalVector,sym.src,sym.dst,map_sub,map_add]
  rw [← sub_eq_iff_eq_add'.mpr e]
  abel

variable [Module.Finite ℤ Γ] [Fintype H] [Fintype I] [Fintype S] [Fintype T]

/-- After translating the layers back, the original orthogonal motions
and physical displacement realize both tilings by the very same piece. -/
theorem exact_physical (sym : P.Symmetry H D) (h : sym.Hypotheses d)
    (hreg : ∀ i j : I, ∃! g : H, g • i = j)
    (hs : ∀ s, Tiling.Polygons (P.source s)) (ht : ∀ t, Tiling.Polygons (P.target t))
    (hw : sym.Witness) (hr : Weights P D w) (i : I) :
    ∃ Q : Set ℂ, Tiling.Tiles (sym.physicalSource (P.src i)) Q (sym.physicalFromSource i) ∧
      Tiling.Tiles (sym.physicalTarget (P.dst i)) Q (sym.physicalAtTarget i) := by
  obtain ⟨U,_,_,_,_,_,_,sel,_,_,_,hQ⟩ := sym.exact_dissection h hreg hs ht hw hr
  exact ⟨_,sym.physical_tiles_of_tiles i (hQ i).2.1 (hQ i).2.2⟩

end Pattern.Symmetry
end Rounding
