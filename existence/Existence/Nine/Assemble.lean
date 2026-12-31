module

public import Existence.Nine.Model
public import Existence.Nine.GeoParent

/-! Specialize the exact balance criterion. The source has three copies
of the nonagon and the target one annulus, with stabilizers of order six
and eighteen respectively. A half-turn places the source in the hole. -/

@[expose] public section
noncomputable section
namespace Existence.Nine
open Rounding DihedralGroup Set

theorem label_regular (i j : H) : ∃! h : H, h • i = j := by
  refine ⟨j * i⁻¹, inv_mul_cancel_right _ _, ?_⟩
  intro h hh
  change h * i = j at hh
  rw [← hh, mul_inv_cancel_right]

private theorem card_H : Nat.card H = 18 := by
  rw [← Nat.card_congr split, Nat.card_sum, Nat.card_zmod]

theorem card_src (s : ZMod 3) : Nat.card (MulAction.stabilizer H s) = 6 := by
  have : MulAction.IsPretransitive H (ZMod 3) := by
    refine ⟨fun i j => ⟨r (((j-i).val : ℕ) : ZMod 9), ?_⟩⟩
    rw [smul_layer, layerAct, map_natCast, ZMod.natCast_zmod_val, add_sub_cancel]
  have h := Subgroup.card_mul_index (MulAction.stabilizer H s)
  rw [MulAction.index_stabilizer_of_transitive, Nat.card_zmod, card_H] at h
  omega

theorem card_dst (t : Unit) : Nat.card (MulAction.stabilizer H t) = 18 := by
  have he : MulAction.stabilizer H t = ⊤ := top_unique fun _ _ => Subsingleton.elim _ _
  rw [he, Subgroup.card_top, card_H]

theorem vv_ne_zero : vv ≠ 0 := by
  refine div_ne_zero ?_ (by norm_num)
  intro h
  have h' := Vz_im
  simp [h] at h'

theorem assemble {w : H → ℂ → ℝ}
    (hc : pat.PeriodCover D) (hp : pat.BoundedPaths D)
    (hw : sym.Witness) (hr : Pattern.Symmetry.Weights pat D w) : Poly.Admits 9 24 := by
  have := cyclotomic_finite (by decide) U_prim vv
  have hh := Pattern.Symmetry.Hypotheses.cyclotomic sym (by decide) U_prim
    vv_ne_zero (by decide +kernel) ae_D g_injective hc hp
  have hne : P.Nonempty := ⟨1, subset_convexHull _ (Hepta.crown 9 1) rfl⟩
  apply (dissects_iff_admits (by decide : 0 < 9)).mp
  refine sym.exact_parent hh label_regular (fun _ => polygons_frame (by decide : 3 ≤ 9))
    (fun _ => polygons_Y) hw hr 1 (IsometryEquiv.neg ℂ) (IsometryEquiv.refl ℂ)
    hne (by norm_num : (2:ℝ) ≠ 0) ?_ ?_ ?_
  · change Neg.neg '' Tiling.shift 0 P ∪ id '' Tiling.shift 0 Y = _
    rw [image_id, shift_zero', shift_zero']
    exact parent_cover
  · change Disjoint (interior (Neg.neg '' Tiling.shift 0 P)) (interior (id '' Tiling.shift 0 Y))
    rw [image_id, shift_zero', shift_zero']
    exact parent_disjoint
  · rw [card_src, card_dst]

end Existence.Nine
