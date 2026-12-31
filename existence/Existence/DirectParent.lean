module

public import Existence.Direct
public import Existence.Glue.Recipes

/-! The direct-motion version of the rounding criterion, adapted from
`families/形式化评估/草稿/Direct.lean`. Keep the two stabilizer actions
and the layer placements explicit until after normalizing the parent. -/

@[expose] public section
noncomputable section
open Rounding Set

namespace Existence

/-- `Tiling.Dissects` with every placement orientation preserving. -/
def DissectsDirect (A : Set ℂ) (k : ℕ) : Prop :=
  ∃ (Q : Set ℂ) (e : Fin k → ℂ ≃ᵢ ℂ), (interior Q).Nonempty ∧ Tiling.Tiles A Q e ∧
    ∀ i, Direct (e i)

theorem Direct.addRight (c : ℂ) : Direct (IsometryEquiv.addRight c) :=
  ⟨1, c, norm_one, fun z => by simp⟩

theorem Direct.resize {a : ℝ} (ha : a ≠ 0) {e : ℂ ≃ᵢ ℂ} (he : Direct e) :
    Direct (Tiling.resize ha e) := by
  obtain ⟨c, b, hc, he⟩ := he
  have ha' : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha
  refine ⟨c, (a : ℂ) * b, hc, fun z => ?_⟩
  change a • e (a⁻¹ • z) = _
  rw [he, Complex.real_smul, Complex.real_smul, Complex.ofReal_inv]
  field_simp

theorem Direct.linear {g : ℂ ≃ₗᵢ[ℝ] ℂ} (h : ∃ c : ℂ, ∀ z, g z = c * z) :
    Direct g.toIsometryEquiv := by
  obtain ⟨c, hc⟩ := h
  refine ⟨c, 0, ?_, fun z => by simp [hc]⟩
  have h1 := g.norm_map 1
  rwa [hc, mul_one, norm_one] at h1

variable {Γ : AddSubgroup ℂ} {I S T H : Type} [Group H]
    [MulAction H I] [MulAction H S] [MulAction H T]
    [Module.Finite ℤ Γ] [Fintype H] [Fintype I] [Fintype S] [Fintype T]
    {D A : Set ℂ} {P : Pattern Γ I S T} {d k : ℕ} {a : ℝ} {w : I → ℂ → ℝ}

/-- `exact_parent` keeping track of the motions: if the symmetry group acts by
rotations and both layer placements are direct, all `k` placements are direct. -/
theorem exact_parent_direct (sym : P.Symmetry H D) (h : sym.Hypotheses d)
    (hreg : ∀ i j : I, ∃! g : H, g • i = j)
    (hs : ∀ s, Tiling.Polygons (P.source s)) (ht : ∀ t, Tiling.Polygons (P.target t))
    (hw : sym.Witness) (hr : Pattern.Symmetry.Weights P D w) (i : I) (u v : ℂ ≃ᵢ ℂ)
    (hne : A.Nonempty) (ha : a ≠ 0)
    (hc : (u '' sym.physicalSource (P.src i)) ∪ (v '' sym.physicalTarget (P.dst i)) =
      Tiling.dilate a A)
    (hd : Disjoint (interior (u '' sym.physicalSource (P.src i)))
      (interior (v '' sym.physicalTarget (P.dst i))))
    (hk : Nat.card (MulAction.stabilizer H (P.src i)) +
      Nat.card (MulAction.stabilizer H (P.dst i)) = k)
    (hrot : ∀ g : H, ∃ c : ℂ, ∀ z, sym.g g z = c * z)
    (hu : Direct u) (hv : Direct v) : DissectsDirect A k := by
  classical
  obtain ⟨Q, h₁, h₂⟩ := sym.exact_physical h hreg hs ht hw hr i
  have hj := (h₁.move u).join (h₂.move v) hd
  rw [hc] at hj
  have hn := hj.normalize ha
  let ι := MulAction.stabilizer H (P.src i) ⊕ MulAction.stabilizer H (P.dst i)
  let _ : Fintype ι := Fintype.ofFinite ι
  have hcard : Fintype.card ι = k := by
    rw [← Nat.card_eq_fintype_card, Nat.card_sum, hk]
  let e := (Fintype.equivFinOfCardEq hcard).symm
  have key : ∀ x : ι, Direct (Tiling.resize (inv_ne_zero ha)
      (Sum.elim (fun g => (sym.physicalFromSource i g).trans u)
        (fun g => (sym.physicalAtTarget i g).trans v) x)) := by
    intro x
    apply Direct.resize
    rcases x with g | g
    · exact (Direct.linear (hrot g.val)).trans hu
    · exact ((Direct.addRight _).trans (Direct.linear (hrot g.val))).trans hv
  refine ⟨_, _, ?_, hn.reindex e, fun j => key (e j)⟩
  apply hn.polygons.solid
  obtain ⟨x, hx⟩ := hne
  rw [← hn.cover] at hx
  obtain ⟨j, hj⟩ := mem_iUnion.mp hx
  exact image_nonempty.mp ⟨_, hj⟩

theorem dissectsDirect_iff {n k : ℕ} :
    DissectsDirect (Hepta.frame n 1) k ↔ SplitsDirect n k := by
  constructor
  · rintro ⟨Q, e, hq, h, hdir⟩
    exact ⟨⟨Q, e, polygons_iff_region.mp h.polygons, hq, h.cover, h.disjoint⟩, hdir⟩
  · rintro ⟨D, hdir⟩
    exact ⟨D.P, D.f, D.thick,
      ⟨polygons_iff_region.mpr D.shape, D.cover, D.apart, fun _ => D.thick⟩, hdir⟩

theorem dissectsDirect_iff_admitsDirect {n k : ℕ} (hn : 0 < n) :
    DissectsDirect (Hepta.frame n 1) k ↔ AdmitsDirect n k :=
  dissectsDirect_iff.trans (splitsDirect_iff_admitsDirect hn)

end Existence
