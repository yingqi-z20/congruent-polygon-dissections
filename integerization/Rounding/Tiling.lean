module

public import Rounding.TilingLayers

@[expose] public section

/-! The two tilings read from one free transitive family of labels.
The unshifted prototype tiles its source layer, and its translate by
the label vector tiles its target layer. -/

noncomputable section
namespace Rounding.Tiling.Layers
open Set
variable {Γ I S T : Type} [Group Γ] [MulAction Γ I] [MulAction Γ S] [MulAction Γ T]
  {D : Set ℂ} (L : Layers Γ I S T D) (i : I)

theorem generic :
    Generic D (L.source (L.src i)) (L.piece i) (L.fromSource i) ∧
    Generic D (L.target (L.dst i)) (L.piece i) (L.atTarget i) := by
  constructor
  · refine ⟨fun g => L.stableS g.val (L.src i), ?_, ?_⟩
    · intro g x hx
      obtain ⟨hd, hs⟩ := (L.mem_move i g.val x).mp hx
      have hsrc : L.src (g.val • i) = L.src i :=
        (L.src_eq g.val i).trans (MulAction.mem_stabilizer_iff.mp g.property)
      rw [← hsrc]
      exact (L.legal _ _ hd hs).1
    · intro x hx
      have hu := L.unique_in_stabilizer i L.src L.src_eq (fun j => L.selected j x)
        (L.outgoing (L.src i) x hx)
      refine (existsUnique_congr fun g => ?_).mpr hu
      exact (L.mem_move i g.val x).trans (and_iff_right hx.2)
  · refine ⟨?_, ?_, ?_⟩
    · intro g x
      exact (L.stableT g.val (L.dst i) (x + L.v i)).trans (L.shift i x)
    · intro g y hy
      obtain ⟨hd, hs⟩ := (L.mem_target i g y).mp hy
      have hdst : L.dst (g.val • i) = L.dst i :=
        (L.dst_eq g.val i).trans (MulAction.mem_stabilizer_iff.mp g.property)
      have hx : y - L.v (g.val • i) ∈ D :=
        (L.shift _ _).mp (by rw [sub_add_cancel]; exact hd)
      have h := (L.legal _ _ hx hs).2
      rw [sub_add_cancel, hdst] at h
      exact h
    · intro y hy
      have hu := L.unique_in_stabilizer i L.dst L.dst_eq
        (fun j => L.selected j (y - L.v j)) (L.incoming (L.dst i) y hy)
      refine (existsUnique_congr fun g => ?_).mpr hu
      exact (L.mem_target i g y).trans (and_iff_right hy.2)

/-- The same finite union of full-dimensional convex polygons works for
both layers. Each family is indexed by the actual stabilizer, and
finiteness of the edge labels alone guarantees finiteness of those groups. -/
theorem read [Finite I] (hd : Dense D) (hq : Cells D (L.piece i))
    (hs : closure (L.source (L.src i) ∩ D) = L.source (L.src i))
    (ht : closure (L.target (L.dst i) ∩ D) = L.target (L.dst i)) :
    Tiles (L.source (L.src i)) (closure (L.piece i)) (L.fromSource i) ∧
    Tiles (L.target (L.dst i)) (closure (L.piece i)) (L.atTarget i) := by
  let _ : Finite Γ := Finite.of_injective _ (L.label_injective i)
  obtain ⟨h1, h2⟩ := L.generic i
  exact ⟨h1.close hd hs hq, h2.close hd ht hq⟩

/-- Direct readout when the two layers are polygonal and the selected
region on one label is decided by finitely many affine comparisons.
Boundedness of the source layer suffices for the chamber argument. -/
theorem read_of_comparisons [Finite I] {J : Type} [Finite J] (F : J → (ℂ →ᵃ[ℝ] ℝ))
    (hd : Dense D) (hreg : ∀ x ∈ D, ∀ j, F j ≠ 0 → F j x ≠ 0)
    (htest : ∀ x ∈ D, ∀ y ∈ D, (∀ j, 0 < F j x ↔ 0 < F j y) →
      (L.selected i x ↔ L.selected i y))
    (hs : Polygons (L.source (L.src i))) (ht : Polygons (L.target (L.dst i))) :
    Tiles (L.source (L.src i)) (closure (L.piece i)) (L.fromSource i) ∧
    Tiles (L.target (L.dst i)) (closure (L.piece i)) (L.atTarget i) := by
  apply L.read i hd _ (hs.closure_inter hd) (ht.closure_inter hd)
  have hsub : L.piece i ⊆ L.source (L.src i) := fun x hx => (L.legal i x hx.1 hx.2).1
  refine Chamber.polygons F hd hreg (fun _ hx => hx.1) (hs.compact.isBounded.subset hsub) ?_
  intro x hx y hy hxy
  have he := htest x hx y hy hxy
  exact ⟨fun hu => ⟨hy, he.mp hu.2⟩, fun hv => ⟨hx, he.mpr hv.2⟩⟩

end Rounding.Tiling.Layers
