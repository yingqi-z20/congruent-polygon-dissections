module

public import Rounding.PatternTiles

@[expose] public section

/-! Different layers can have different origins. Translate the prototype by
the source offset, and translate each enclosing region by its own offset.
The placements in physical coordinates then have the original orthogonal
linear parts, with the physical edge vector applied first on the target. -/

noncomputable section
open MeasureTheory Set
namespace Rounding.Tiling

/-- Convert a set of computational coordinates to physical points at offset a. -/
def shift (a : ℂ) (U : Set ℂ) : Set ℂ := (fun x => x + a) '' U

@[simp] theorem mem_shift {a x : ℂ} {U : Set ℂ} : x ∈ shift a U ↔ x - a ∈ U := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    rwa [add_sub_cancel_right]
  · exact fun h => ⟨x - a, h, sub_add_cancel x a⟩

theorem interior_shift (a : ℂ) (U : Set ℂ) : interior (shift a U) = shift a (interior U) :=
  ((IsometryEquiv.addRight a).toHomeomorph.image_interior U).symm

theorem Polygons.translate {U : Set ℂ} (h : Polygons U) (a : ℂ) : Polygons (shift a U) := by
  obtain ⟨K, hK, hc, rfl⟩ := h
  refine ⟨shift a '' K, hK.image _, ?_, image_sUnion⟩
  rintro _ ⟨C, hC, rfl⟩
  obtain ⟨⟨V, hV, rfl⟩, hi⟩ := hc C hC
  refine ⟨⟨shift a V, hV.image _, ?_⟩, ?_⟩
  · exact (AffineEquiv.vaddConst ℝ a).toAffineMap.image_convexHull V
  · rw [interior_shift]
    exact hi.image _

/-- Change the origin of the prototype and the tiled region independently.
The new placements need only intertwine the given translations. -/
theorem Tiles.change_origin {ι : Type} {P C : Set ℂ} {e f : ι → ℂ ≃ᵢ ℂ}
    (h : Tiles P C e) (a b : ℂ) (he : ∀ i x, f i (x + a) = e i x + b) :
    Tiles (shift b P) (shift a C) f := by
  have hi (i : ι) : f i '' shift a C = shift b (e i '' C) := by
    unfold shift
    rw [image_image, image_image]
    exact image_congr fun x _ => he i x
  refine ⟨h.polygons.translate a, ?_, ?_, ?_⟩
  · calc
      _ = ⋃ i, shift b (e i '' C) := iUnion_congr hi
      _ = shift b (⋃ i, e i '' C) := image_iUnion.symm
      _ = shift b P := congrArg (shift b) h.cover
  · intro i j hij
    rw [hi, hi, interior_shift, interior_shift]
    exact disjoint_image_of_injective (fun _ _ hxy => add_right_cancel hxy) (h.disjoint hij)
  · intro hp
    rw [interior_shift] at hp ⊢
    exact image_nonempty.mpr (h.solid (image_nonempty.mp hp))

end Rounding.Tiling

namespace Rounding.Pattern.Symmetry

variable {Γ : AddSubgroup ℂ} {I S T : Type} {P : Pattern Γ I S T}
  {D : Set ℂ} {H : Type} [Group H] [MulAction H I] [MulAction H S] [MulAction H T]
  (sym : P.Symmetry H D)

def physicalSource (s : S) : Set ℂ := Tiling.shift (sym.p (.inl s)) (P.source s)

def physicalTarget (t : T) : Set ℂ := Tiling.shift (sym.p (.inr t)) (P.target t)

def physicalPiece (i : I) (C : Set ℂ) : Set ℂ := Tiling.shift (sym.p (.inl (P.src i))) C

def physicalVector (i : I) : ℂ :=
  (P.v i : ℂ) + sym.p (.inr (P.dst i)) - sym.p (.inl (P.src i))

def physicalFromSource (i : I) (h : MulAction.stabilizer H (P.src i)) : ℂ ≃ᵢ ℂ :=
  (sym.g h.val).toIsometryEquiv

def physicalAtTarget (i : I) (h : MulAction.stabilizer H (P.dst i)) : ℂ ≃ᵢ ℂ :=
  (IsometryEquiv.addRight (sym.physicalVector i)).trans (sym.g h.val).toIsometryEquiv

theorem physical_source_apply (i : I) (h : MulAction.stabilizer H (P.src i)) (x : ℂ) :
    sym.physicalFromSource i h (x + sym.p (.inl (P.src i))) =
      sym.fromSource i h x + sym.p (.inl (P.src i)) := by
  have he : h.val • P.src i = P.src i := MulAction.mem_stabilizer_iff.mp h.property
  have hp := sym.physical h.val (.inl (P.src i)) x
  rw [actTag_inl, he] at hp
  exact hp.symm

theorem physical_target_apply (i : I) (h : MulAction.stabilizer H (P.dst i)) (x : ℂ) :
    sym.physicalAtTarget i h (x + sym.p (.inl (P.src i))) =
      sym.atTarget i h x + sym.p (.inr (P.dst i)) := by
  have he : h.val • P.dst i = P.dst i := MulAction.mem_stabilizer_iff.mp h.property
  have hp := sym.physical h.val (.inr (P.dst i)) (x + (P.v i : ℂ))
  rw [actTag_inr, he] at hp
  change sym.g h.val (x + sym.p (.inl (P.src i)) + sym.physicalVector i) = _
  rw [physicalVector, add_assoc, add_sub_cancel, ← add_assoc]
  exact hp.symm

/-- Both tilings use the same prototype, also when the two offsets differ. -/
theorem physical_tiles_of_tiles (i : I) {C : Set ℂ}
    (hs : Tiling.Tiles (P.source (P.src i)) C (sym.fromSource i))
    (ht : Tiling.Tiles (P.target (P.dst i)) C (sym.atTarget i)) :
    Tiling.Tiles (sym.physicalSource (P.src i)) (sym.physicalPiece i C)
      (sym.physicalFromSource i) ∧
    Tiling.Tiles (sym.physicalTarget (P.dst i)) (sym.physicalPiece i C)
      (sym.physicalAtTarget i) :=
  ⟨hs.change_origin _ _ (sym.physical_source_apply i),
   ht.change_origin _ _ (sym.physical_target_apply i)⟩

/-- Move the almost-everywhere statement back to the physical source
coordinates together with the two geometric conclusions. -/
theorem physical_read (i : I) {C : Set ℂ} {selected : I → ℂ → Prop}
    (ha : ∀ᵐ x ∂volume, x ∈ C ↔ selected i x)
    (hs : Tiling.Tiles (P.source (P.src i)) C (sym.fromSource i))
    (ht : Tiling.Tiles (P.target (P.dst i)) C (sym.atTarget i)) :
    IsClosed (sym.physicalPiece i C) ∧
      (∀ᵐ x ∂volume, x ∈ sym.physicalPiece i C ↔ selected i (x - sym.p (.inl (P.src i)))) ∧
      Tiling.Tiles (sym.physicalSource (P.src i)) (sym.physicalPiece i C)
        (sym.physicalFromSource i) ∧
      Tiling.Tiles (sym.physicalTarget (P.dst i)) (sym.physicalPiece i C)
        (sym.physicalAtTarget i) := by
  have h := sym.physical_tiles_of_tiles i hs ht
  refine ⟨h.1.polygons.compact.isClosed, ?_, h⟩
  have hp := (measurePreserving_sub_right volume
    (sym.p (.inl (P.src i)))).quasiMeasurePreserving.ae ha
  simpa only [physicalPiece, Tiling.mem_shift] using hp

/-- The pattern matching theorem expressed entirely in physical coordinates
on the output side. -/
theorem physical_tiles [Fintype I] [Fintype H] [Countable Γ]
    (hD : ∀ᵐ x ∂volume, x ∈ D)
    (hadd : ∀ x ∈ D, ∀ a : Γ, x + (a : ℂ) ∈ D)
    (hreg : ∀ i j : I, ∃! h : H, h • i = j)
    (hs : ∀ s, Tiling.Polygons (P.source s)) (ht : ∀ t, Tiling.Polygons (P.target t))
    (selected : I → ℂ → Prop) (hm : P.Matched D selected)
    (hp : ∀ i, Piecewise D (selected i))
    (he : ∀ h : H, ∀ i x, x ∈ D → (selected (h • i) (sym.move h (.inl (P.src i)) x) ↔ selected i x))
    (i : I) :
    ∃ Q : Set ℂ, IsClosed Q ∧
      (∀ᵐ x ∂volume, x ∈ Q ↔ selected i (x - sym.p (.inl (P.src i)))) ∧
      Tiling.Tiles (sym.physicalSource (P.src i)) Q (sym.physicalFromSource i) ∧
      Tiling.Tiles (sym.physicalTarget (P.dst i)) Q (sym.physicalAtTarget i) := by
  obtain ⟨C, _, ha, hs', ht'⟩ := sym.tiles hD hadd hreg hs ht selected hm hp he i
  exact ⟨sym.physicalPiece i C, sym.physical_read i ha hs' ht'⟩

end Rounding.Pattern.Symmetry
