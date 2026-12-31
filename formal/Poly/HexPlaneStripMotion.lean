module

public import Poly.HexPlaneStrip
public import Poly.Tiling

@[expose] public section

/-! Transport a whole swept strip by a rigid motion, including reflections. -/

noncomputable section
namespace Poly.HexStrip
open Hepta Set

theorem iso_sub (g : Iso) (x y : ℂ) :
    g.toRealLinearIsometryEquiv (x-y) = g x - g y := by
  rw [map_sub, IsometryEquiv.toRealLinearIsometryEquiv_apply,
    IsometryEquiv.toRealLinearIsometryEquiv_apply]
  abel

theorem iso_para (g : Iso) (p u v : ℂ) : g '' para p u v =
    para (g p) (g.toRealLinearIsometryEquiv u) (g.toRealLinearIsometryEquiv v) := by
  have eq (a b : ℝ) : g (p + a • u + b • v) =
      g p + a • g.toRealLinearIsometryEquiv u + b • g.toRealLinearIsometryEquiv v := by
    have e := iso_sub g (p + a • u + b • v) p
    rw [add_assoc, add_sub_cancel_left, map_add, map_smul, map_smul] at e
    rw [add_assoc, add_assoc, e, add_sub_cancel]
  ext z
  constructor
  · rintro ⟨_,⟨a,ha,b,hb,rfl⟩,rfl⟩
    exact ⟨a,ha,b,hb,eq a b⟩
  · rintro ⟨a,ha,b,hb,rfl⟩
    exact ⟨_,⟨a,ha,b,hb,rfl⟩,eq a b⟩

theorem iso_height_ne (g : Iso) {u v : ℂ} (hu : u ≠ 0) (hv : height u v ≠ 0) :
    height (g.toRealLinearIsometryEquiv u) (g.toRealLinearIsometryEquiv v) ≠ 0 := by
  let L := g.toRealLinearIsometryEquiv
  have h : L u ≠ 0 := mt L.map_eq_zero_iff.mp hu
  intro he
  obtain ⟨t,ht⟩ := (height_eq h).mp (show height (L u) (L v) = height (L u) 0 by
    rw [map_zero]; exact he)
  rw [zero_add, ← map_smul] at ht
  apply hv
  rw [L.injective ht, map_smul, height_self, smul_zero]

namespace Strip

variable {P : Set ℂ}

/-- The transformed strip uses the same indexing along the path. -/
def image (h : Strip P) (g : Iso) : Strip (g '' P) where
  m := h.m
  pos := h.pos
  p := g ∘ h.p
  w := g.toRealLinearIsometryEquiv h.w
  wn := mt g.toRealLinearIsometryEquiv.map_eq_zero_iff.mp h.wn
  nonparallel i := by
    simp only [Function.comp_apply, ← iso_sub g]
    exact iso_height_ne g h.wn (h.nonparallel i)
  tiling := by
    have ht := h.tiling.image g
    simp only [iso_para, iso_sub] at ht
    exact ht

@[simp] theorem image_width (h : Strip P) (g : Iso) : ‖(h.image g).w‖ = ‖h.w‖ :=
  g.toRealLinearIsometryEquiv.norm_map _

@[simp] theorem image_length (h : Strip P) (g : Iso) (i : ℕ) :
    ‖(h.image g).p (i+1) - (h.image g).p i‖ = ‖h.p (i+1) - h.p i‖ := by
  change ‖g _ - g _‖ = _
  rw [← dist_eq_norm, g.dist_eq, dist_eq_norm]

end Strip
end Poly.HexStrip
