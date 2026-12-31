module

public import Rounding.LayerAction

/-! Transport the labelled multigraph through a symmetry and a change of base.
The offset correction depends on the layer. Each edge is indexed by its source. -/

@[expose] public section
noncomputable section
namespace Rounding.Pattern.Symmetry
variable {Γ : AddSubgroup ℂ} {I S T : Type} {P : Pattern Γ I S T}
    {H : Type} [Group H] [MulAction H I] [MulAction H S] [MulAction H T]
    {D : Set ℂ} (sym : P.Symmetry H D)
    (z : ℂ) (hz : ∀ a : Γ, z + (a : ℂ) ∈ D) (h : H) (b : Γ)

theorem coord (u : S ⊕ T) (a : Γ) :
    sym.g h z + (b : ℂ) + ((sym.rot h a + sym.δ h u - b : Γ) : ℂ) =
      sym.move h u (z + (a : ℂ)) := by
  rw [sym.move_apply, AddSubgroup.coe_sub, AddSubgroup.coe_add, sym.coe_rot,
    map_add, add_assoc, add_sub_cancel, add_assoc]

include hz in
theorem shifted (a : Γ) : sym.g h z + (b : ℂ) + (a : ℂ) ∈ D := by
  obtain ⟨c,hc⟩ := (sym.rot h).surjective (b+a)
  rw [add_assoc, ← AddSubgroup.coe_add, ← hc, sym.coe_rot, ← map_add, sym.stable]
  exact hz c

def offset (u : S ⊕ T) : Γ ≃ Γ :=
  ((sym.rot h).toEquiv.trans (Equiv.addRight (sym.δ h u))).trans (Equiv.subRight b)

@[simp] theorem offset_apply (u : S ⊕ T) (a : Γ) :
    sym.offset h b u a = sym.rot h a + sym.δ h u - b := rfl

def vertices : P.V z ≃ P.V (sym.g h z + (b : ℂ)) :=
  Equiv.subtypeEquiv ((actTag h).prodShear (sym.offset h b)) fun t => by
    change _ ↔ sym.g h z + (b : ℂ) + ((sym.rot h t.2 + sym.δ h t.1 - b : Γ) : ℂ) ∈
      P.layer (actTag h t.1)
    rw [sym.coord]
    exact (sym.layer h t.1 _ (hz t.2)).symm

def edges : P.E z ≃ P.E (sym.g h z + (b : ℂ)) :=
  Equiv.subtypeEquiv ((MulAction.toPerm h).prodShear
    (fun i => sym.offset h b (.inl (P.src i)))) fun t => by
    change _ ↔ sym.g h z + (b : ℂ) +
      ((sym.rot h t.2 + sym.δ h (.inl (P.src t.1)) - b : Γ) : ℂ) ∈ P.legal (h • t.1)
    rw [sym.coord]
    exact (sym.legal h t.1 _ (hz t.2)).symm

def iso : Orbit.Iso (P.graph z) (P.graph (sym.g h z + (b : ℂ))) where
  vertex := sym.vertices z hz h b
  edge := sym.edges z hz h b
  src e := by
    apply Subtype.ext
    exact Prod.ext (congrArg Sum.inl (sym.src h e.val.1).symm) rfl
  dst e := by
    apply Subtype.ext
    refine Prod.ext (congrArg Sum.inr (sym.dst h e.val.1).symm) ?_
    change sym.rot h (e.val.2 + P.v e.val.1) + sym.δ h (.inr (P.dst e.val.1)) - b =
      sym.rot h e.val.2 + sym.δ h (.inl (P.src e.val.1)) - b + P.v (h • e.val.1)
    rw [map_add, add_assoc, sym.rot_v, ← add_assoc, add_sub_right_comm]

@[simp] theorem iso_vertex (u : P.V z) : ((sym.iso z hz h b).vertex u).val =
    (actTag h u.val.1, sym.rot h u.val.2 + sym.δ h u.val.1 - b) := rfl

@[simp] theorem iso_edge (e : P.E z) : ((sym.iso z hz h b).edge e).val =
    (h • e.val.1, sym.rot h e.val.2 + sym.δ h (.inl (P.src e.val.1)) - b) := rfl

theorem iso_side (u : P.V z) :
    P.side (sym.g h z + (b : ℂ)) ((sym.iso z hz h b).vertex u) = P.side z u := by
  rw [side, side, sym.iso_vertex]
  cases u.val.1 <;> rfl

theorem vertex_coord (u : P.V z) :
    sym.g h z + (b : ℂ) + (((sym.iso z hz h b).vertex u).val.2 : ℂ) =
      sym.move h u.val.1 (z + (u.val.2 : ℂ)) :=
  sym.coord z h b u.val.1 u.val.2

theorem edge_coord (e : P.E z) :
    sym.g h z + (b : ℂ) + (((sym.iso z hz h b).edge e).val.2 : ℂ) =
      sym.move h (.inl (P.src e.val.1)) (z + (e.val.2 : ℂ)) :=
  sym.coord z h b (.inl (P.src e.val.1)) e.val.2

end Rounding.Pattern.Symmetry
