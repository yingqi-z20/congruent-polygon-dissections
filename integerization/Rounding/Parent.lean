module

public import Rounding.Application
public import Rounding.Normalize

/-! Read a complete dissection when the two layers fit together inside a
scaled parent. Its number of pieces is the sum of the two stabilizer sizes. -/
@[expose] public section
noncomputable section
namespace Rounding
open Set
open scoped Classical

namespace Tiling

/-- A nondegenerate polygonal prototype and exactly k placements. -/
def Dissects (A : Set ℂ) (k : ℕ) : Prop :=
  ∃ (Q : Set ℂ) (e : Fin k → ℂ ≃ᵢ ℂ), (interior Q).Nonempty ∧ Tiles A Q e

theorem Tiles.dissects {A Q : Set ℂ} {ι : Type} [Finite ι] {f : ι → ℂ ≃ᵢ ℂ}
    {k : ℕ} (h : Tiles A Q f) (hne : A.Nonempty) (hk : Nat.card ι = k) : Dissects A k := by
  let _ := Fintype.ofFinite ι
  have hc : Fintype.card ι = k := by rwa [← Nat.card_eq_fintype_card]
  let u := (Fintype.equivFinOfCardEq hc).symm
  refine ⟨_,_,h.polygons.solid ?_,h.reindex u⟩
  obtain ⟨x,hx⟩ := hne
  rw [← h.cover] at hx
  obtain ⟨i,hi⟩ := mem_iUnion.mp hx
  exact image_nonempty.mp ⟨_,hi⟩

theorem Tiles.assemble {A A' Q P : Set ℂ} {ι κ : Type} [Finite ι] [Finite κ]
    {f : ι → ℂ ≃ᵢ ℂ} {g : κ → ℂ ≃ᵢ ℂ} {a : ℝ} {k : ℕ}
    (h : Tiles A Q f) (h' : Tiles A' Q g) (u v : ℂ ≃ᵢ ℂ)
    (hne : P.Nonempty) (ha : a ≠ 0) (hc : (u '' A) ∪ (v '' A') = dilate a P)
    (hd : Disjoint (interior (u '' A)) (interior (v '' A')))
    (hk : Nat.card ι + Nat.card κ = k) : Dissects P k := by
  have ht := (h.move u).join (h'.move v) hd
  rw [hc] at ht
  exact (ht.normalize ha).dissects hne (Nat.card_sum.trans hk)

end Tiling

namespace Pattern.Symmetry
variable {Γ : AddSubgroup ℂ} {I S T H : Type} [Group H]
    [MulAction H I] [MulAction H S] [MulAction H T]
    [Module.Finite ℤ Γ] [Fintype H] [Fintype I] [Fintype S] [Fintype T]
    {D A : Set ℂ} {P : Pattern Γ I S T} {d k : ℕ} {a : ℝ} {w : I → ℂ → ℝ}

/-- The two placements of the enclosing layers are free choices. Both
families apply their isometries to all components of a single prototype. -/
theorem exact_parent (sym : P.Symmetry H D) (h : sym.Hypotheses d)
    (hreg : ∀ i j : I, ∃! g : H, g • i = j)
    (hs : ∀ s, Tiling.Polygons (P.source s)) (ht : ∀ t, Tiling.Polygons (P.target t))
    (hw : sym.Witness) (hr : Weights P D w) (i : I) (u v : ℂ ≃ᵢ ℂ)
    (hne : A.Nonempty) (ha : a ≠ 0)
    (hc : (u '' sym.physicalSource (P.src i)) ∪ (v '' sym.physicalTarget (P.dst i)) =
      Tiling.dilate a A)
    (hd : Disjoint (interior (u '' sym.physicalSource (P.src i)))
      (interior (v '' sym.physicalTarget (P.dst i))))
    (hk : Nat.card (MulAction.stabilizer H (P.src i)) +
      Nat.card (MulAction.stabilizer H (P.dst i)) = k) : Tiling.Dissects A k := by
  obtain ⟨_,h₁,h₂⟩ := sym.exact_physical h hreg hs ht hw hr i
  exact h₁.assemble h₂ u v hne ha hc hd hk

end Pattern.Symmetry
end Rounding
