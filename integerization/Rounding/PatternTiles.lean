module

public import Rounding.PatternTilesBasic
public import Rounding.PatternTilesDomain
public import Rounding.Tiling

@[expose] public section

/-! Reading polygonal tilings directly from an equivariant matching on a
pattern. One conull set, invariant under all group motions and translations,
works for every label. -/

noncomputable section
open MeasureTheory Set
namespace Rounding.Pattern.Symmetry

variable {Γ : AddSubgroup ℂ} {I S T : Type} {P : Pattern Γ I S T}
  {D : Set ℂ} {H : Type} [Group H] [MulAction H I] [MulAction H S] [MulAction H T]
  (sym : P.Symmetry H D)

def fromSource (i : I) (h : MulAction.stabilizer H (P.src i)) : ℂ ≃ᵢ ℂ :=
  sym.move h.val (.inl (P.src i))

def atTarget (i : I) (h : MulAction.stabilizer H (P.dst i)) : ℂ ≃ᵢ ℂ :=
  (IsometryEquiv.addRight (P.v i : ℂ)).trans (sym.move h.val (.inr (P.dst i)))

private def asLayers (hreg : ∀ i j : I, ∃! h : H, h • i = j)
    (selected : I → ℂ → Prop) (hm : P.Matched D selected)
    (he : ∀ h : H, ∀ i x, x ∈ D → (selected (h • i) (sym.move h (.inl (P.src i)) x) ↔ selected i x))
    {E : Set ℂ} (hE : E ⊆ D) (hg : ∀ h x, sym.g h x ∈ E ↔ x ∈ E)
    (ha : ∀ a : Γ, ∀ x, x + (a : ℂ) ∈ E ↔ x ∈ E) :
    Tiling.Layers H I S T E where
  moveS := fun h s => sym.move h (.inl s)
  moveT := fun h t => sym.move h (.inr t)
  src := P.src
  dst := P.dst
  v := fun i => (P.v i : ℂ)
  source := P.source
  target := P.target
  selected := selected
  regular := hreg
  src_eq := sym.src
  dst_eq := sym.dst
  translate := sym.move_edge
  stableS h s x := (ha (sym.δ h (.inl s)) (sym.g h x)).trans (hg h x)
  stableT h t x := (ha (sym.δ h (.inr t)) (sym.g h x)).trans (hg h x)
  shift i := ha (P.v i)
  equiv h i x hx := he h i x (hE hx)
  legal i x hx hi := P.ends i x (hm.legal i x (hE hx) hi)
  outgoing s x hx := hm.outgoing s x ⟨hx.1, hE hx.2⟩
  incoming t y hy := hm.incoming t y ⟨hy.1, hE hy.2⟩

/-- Simultaneous exact agreement for all labels on an invariant dense
subset. The closures are taken after discarding the exceptional walls. -/
theorem tiles_on [Fintype I] [Fintype H] [Countable Γ]
    (hD : ∀ᵐ x ∂volume, x ∈ D)
    (hadd : ∀ x ∈ D, ∀ a : Γ, x + (a : ℂ) ∈ D)
    (hreg : ∀ i j : I, ∃! h : H, h • i = j)
    (hs : ∀ s, Tiling.Polygons (P.source s)) (ht : ∀ t, Tiling.Polygons (P.target t))
    (selected : I → ℂ → Prop) (hm : P.Matched D selected)
    (hp : ∀ i, Piecewise D (selected i))
    (he : ∀ h : H, ∀ i x, x ∈ D → (selected (h • i) (sym.move h (.inl (P.src i)) x) ↔ selected i x)) :
    ∃ E ⊆ D, Dense E ∧ (∀ᵐ x ∂volume, x ∈ E) ∧ (OffLines D → OffLines E) ∧
      (∀ h x, sym.g h x ∈ E ↔ x ∈ E) ∧ (∀ a : Γ, ∀ x, x + (a : ℂ) ∈ E ↔ x ∈ E) ∧
      ∀ i : I, let C := closure {x : ℂ | x ∈ E ∧ selected i x}
        (∀ x ∈ E, x ∈ C ↔ selected i x) ∧
        Tiling.Tiles (P.source (P.src i)) C (sym.fromSource i) ∧
        Tiling.Tiles (P.target (P.dst i)) C (sym.atTarget i) := by
  unfold Piecewise at hp
  choose W hw using hp
  let F : (Σ i : I, W i) → (ℂ →ᵃ[ℝ] ℝ) := fun p => p.2.val
  obtain ⟨E, hE, hd, hae, hlines, hwall, hg, ha⟩ := sym.avoid_walls F hD hadd
  let L := sym.asLayers hreg selected hm he hE hg ha
  refine ⟨E, hE, hd, hae, hlines, hg, ha, ?_⟩
  intro i
  have hsub : L.piece i ⊆ P.source (P.src i) := fun x hx => (L.legal i x hx.1 hx.2).1
  have hc : Tiling.Cells E (L.piece i) := by
    refine Chamber.polygons (fun j : W i => j.val) hd
      (fun x hx j => hwall x hx ⟨i, j⟩) (fun _ hx => hx.1)
      ((hs _).compact.isBounded.subset hsub) ?_
    intro x hx y hy htst
    have hxy := hw i x (hE hx) y (hE hy) (fun l hl => htst ⟨l, hl⟩)
    change (x ∈ E ∧ selected i x) ↔ (y ∈ E ∧ selected i y)
    rw [hxy, and_iff_right hx, and_iff_right hy]
  have htiled := L.read i hd hc ((hs _).closure_inter hd) ((ht _).closure_inter hd)
  refine ⟨?_, htiled⟩
  intro x hx
  change x ∈ closure (L.piece i) ↔ selected i x
  refine (and_iff_left hx).symm.trans ?_
  change x ∈ closure (L.piece i) ∩ E ↔ selected i x
  rw [hc.2.1]
  exact and_iff_right hx

/-- One closed polygonal prototype agrees almost everywhere with the
selected label. Its source and target copies give genuine tilings. -/
theorem tiles [Fintype I] [Fintype H] [Countable Γ]
    (hD : ∀ᵐ x ∂volume, x ∈ D)
    (hadd : ∀ x ∈ D, ∀ a : Γ, x + (a : ℂ) ∈ D)
    (hreg : ∀ i j : I, ∃! h : H, h • i = j)
    (hs : ∀ s, Tiling.Polygons (P.source s)) (ht : ∀ t, Tiling.Polygons (P.target t))
    (selected : I → ℂ → Prop) (hm : P.Matched D selected)
    (hp : ∀ i, Piecewise D (selected i))
    (he : ∀ h : H, ∀ i x, x ∈ D → (selected (h • i) (sym.move h (.inl (P.src i)) x) ↔ selected i x))
    (i : I) :
    ∃ C : Set ℂ, IsClosed C ∧ (∀ᵐ x ∂volume, x ∈ C ↔ selected i x) ∧
      Tiling.Tiles (P.source (P.src i)) C (sym.fromSource i) ∧
      Tiling.Tiles (P.target (P.dst i)) C (sym.atTarget i) := by
  obtain ⟨E, _, _, hae, _, _, _, h⟩ := sym.tiles_on hD hadd hreg hs ht selected hm hp he
  exact ⟨closure {x : ℂ | x ∈ E ∧ selected i x}, isClosed_closure,
    hae.mono (h i).1, (h i).2⟩

end Rounding.Pattern.Symmetry
