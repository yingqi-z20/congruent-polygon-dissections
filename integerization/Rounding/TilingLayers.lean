module

public import Rounding.TilingClosure

@[expose] public section

/-! A label i carries a vector from a source layer to a target layer.
The free transitive action on labels identifies all labels with a fixed
endpoint layer with its stabilizer. The isometries for the two layers may
differ because each layer can use its own coordinate origin. -/

noncomputable section
namespace Rounding.Tiling
open Set

structure Layers (Γ I S T : Type) [Group Γ] [MulAction Γ I] [MulAction Γ S]
    [MulAction Γ T] (D : Set ℂ) where
  moveS : Γ → S → (ℂ ≃ᵢ ℂ)
  moveT : Γ → T → (ℂ ≃ᵢ ℂ)
  src : I → S
  dst : I → T
  v : I → ℂ
  source : S → Set ℂ
  target : T → Set ℂ
  selected : I → ℂ → Prop
  regular : ∀ i j : I, ∃! g : Γ, g • i = j
  src_eq : ∀ g : Γ, ∀ i, src (g • i) = g • src i
  dst_eq : ∀ g : Γ, ∀ i, dst (g • i) = g • dst i
  translate : ∀ g i x, moveT g (dst i) (x + v i) = moveS g (src i) x + v (g • i)
  stableS : ∀ g s x, moveS g s x ∈ D ↔ x ∈ D
  stableT : ∀ g t x, moveT g t x ∈ D ↔ x ∈ D
  shift : ∀ i x, x + v i ∈ D ↔ x ∈ D
  equiv : ∀ g i x, x ∈ D → (selected (g • i) (moveS g (src i) x) ↔ selected i x)
  legal : ∀ i x, x ∈ D → selected i x → x ∈ source (src i) ∧ x + v i ∈ target (dst i)
  outgoing : ∀ s, ∀ x ∈ source s ∩ D, ∃! i, src i = s ∧ selected i x
  incoming : ∀ t, ∀ y ∈ target t ∩ D, ∃! i, dst i = t ∧ selected i (y - v i)

namespace Layers
variable {Γ I S T : Type} [Group Γ] [MulAction Γ I] [MulAction Γ S] [MulAction Γ T]
  {D : Set ℂ}
variable (L : Layers Γ I S T D) (i : I)

def piece : Set ℂ := {x | x ∈ D ∧ L.selected i x}

def fromSource (g : MulAction.stabilizer Γ (L.src i)) : ℂ ≃ᵢ ℂ := L.moveS g (L.src i)

def atTarget (g : MulAction.stabilizer Γ (L.dst i)) : ℂ ≃ᵢ ℂ :=
  (IsometryEquiv.addRight (L.v i)).trans (L.moveT g (L.dst i))

include L in
theorem label_injective : Function.Injective (fun g : Γ => g • i) :=
  fun _ h he => (L.regular i (h • i)).unique he rfl

include L in
/-- The labels incident to a specified layer are parametrized without
multiplicity by the stabilizer of that layer. -/
theorem unique_in_stabilizer {U : Type} [MulAction Γ U] (f : I → U)
    (hf : ∀ g : Γ, ∀ j, f (g • j) = g • f j) (p : I → Prop)
    (h : ∃! j, f j = f i ∧ p j) :
    ∃! g : MulAction.stabilizer Γ (f i), p (g.val • i) := by
  obtain ⟨j, ⟨hj, hp⟩, hu⟩ := h
  obtain ⟨g, hg, _⟩ := L.regular i j
  have hfix : g • f i = f i := by rw [← hf, hg, hj]
  let g' : MulAction.stabilizer Γ (f i) := ⟨g, MulAction.mem_stabilizer_iff.mpr hfix⟩
  have he : g'.val • i = j := hg
  refine ⟨g', by simpa only [he] using hp, ?_⟩
  intro g'' hp'
  have hlabel : f (g''.val • i) = f i :=
    (hf g''.val i).trans (MulAction.mem_stabilizer_iff.mp g''.property)
  exact Subtype.ext (L.label_injective i ((hu _ ⟨hlabel, hp'⟩).trans he.symm))

theorem mem_move (g : Γ) (x : ℂ) :
    x ∈ L.moveS g (L.src i) '' L.piece i ↔ x ∈ D ∧ L.selected (g • i) x := by
  constructor
  · rintro ⟨y, ⟨hy, hs⟩, rfl⟩
    exact ⟨(L.stableS g (L.src i) y).mpr hy, (L.equiv g i y hy).mpr hs⟩
  · rintro ⟨hx, hs⟩
    obtain ⟨y, rfl⟩ := (L.moveS g (L.src i)).surjective x
    have hy := (L.stableS g (L.src i) y).mp hx
    exact ⟨y, ⟨hy, (L.equiv g i y hy).mp hs⟩, rfl⟩

theorem mem_target (g : MulAction.stabilizer Γ (L.dst i)) (y : ℂ) :
    y ∈ L.atTarget i g '' L.piece i ↔ y ∈ D ∧
      L.selected (g.val • i) (y - L.v (g.val • i)) := by
  have he : y ∈ L.atTarget i g '' L.piece i ↔
      y - L.v (g.val • i) ∈ L.moveS g.val (L.src i) '' L.piece i := by
    constructor
    · rintro ⟨x, hx, rfl⟩
      refine ⟨x, hx, ?_⟩
      rw [atTarget, IsometryEquiv.trans_apply, IsometryEquiv.addRight_apply,
        L.translate, add_sub_cancel_right]
    · rintro ⟨x, hx, he⟩
      refine ⟨x, hx, ?_⟩
      rw [atTarget, IsometryEquiv.trans_apply, IsometryEquiv.addRight_apply,
        L.translate, he, sub_add_cancel]
  have hd := L.shift (g.val • i) (y - L.v (g.val • i))
  rw [sub_add_cancel] at hd
  rw [he, L.mem_move, ← hd]

end Layers
end Rounding.Tiling
