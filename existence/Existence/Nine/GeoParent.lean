module

public import Existence.Nine.Geo

/-! Exact placement of the two physical layers.  The small nonagon
is turned by a half-turn before the complementary layer is added. -/
@[expose] public section
noncomputable section

namespace Existence.Nine
open Poly.Winding Complex DihedralGroup Set Geo

theorem polygons_Y0 : Rounding.Tiling.Polygons Y0 :=
  polygons_union (polygons_tri pos_Yfirst) (polygons_tri pos_Ysecond)

theorem polygons_Y : Rounding.Tiling.Polygons Y := by
  have he : Y = ⋃ h : H, (g h).toIsometryEquiv '' Y0 := by
    ext x
    rw [Y0_cover, mem_iUnion]
    apply exists_congr
    intro j
    constructor
    · exact fun hx => ⟨_, hx, (g_apply _ _).trans (gf_inv' j x)⟩
    · rintro ⟨y,hy,rfl⟩
      change gf j⁻¹ (g j y) ∈ Y0
      rwa [g_apply, gf_inv]
  rw [he, polygons_iff_region]
  exact Poly.region_iUnion fun h => (polygons_iff_region.mp polygons_Y0).image _

theorem mem_negative {x : ℂ} :
    x ∈ Neg.neg '' P ↔ ∀ k : ℕ, k < 9 → (U^k * x).re ≤ cr := by
  have he : x ∈ Neg.neg '' P ↔ -x ∈ P :=
    ⟨by rintro ⟨y,hy,rfl⟩; simpa using hy, fun h => ⟨_,h,neg_neg _⟩⟩
  rw [he, mem_P]
  simp only [mul_neg, neg_re, neg_le_neg_iff]

theorem mem_double {x : ℂ} :
    x ∈ Rounding.Tiling.dilate 2 P ↔ ∀ k : ℕ, k < 9 → -(2*cr) ≤ (U^k * x).re := by
  rw [← mem_half_P]
  simp only [Rounding.Tiling.dilate, real_smul, ofReal_ofNat]
  constructor
  · rintro ⟨y,hy,rfl⟩
    simpa using hy
  · exact fun h => ⟨_,h,mul_div_cancel₀ _ two_ne_zero⟩


theorem parent_cover : Neg.neg '' P ∪ Y = Rounding.Tiling.dilate 2 P := by
  ext x
  rw [mem_union, mem_double]
  constructor
  · rintro (⟨y,hy,rfl⟩|hy)
    · intro k _
      rw [mul_neg, neg_re, neg_le_neg_iff]
      refine (re_le_norm _).trans ?_
      rw [norm_mul, norm_pow, norm_U, one_pow, one_mul]
      linarith [norm_P hy, cr_half]
    · exact hy.1
  · intro h
    by_cases hx : x ∈ Neg.neg '' P
    · exact Or.inl hx
    rw [mem_negative] at hx
    push Not at hx
    obtain ⟨k,hk,he⟩ := hx
    exact Or.inr ⟨h, k, hk, he.le⟩

theorem parent_disjoint : Disjoint (interior (Neg.neg '' P)) (interior Y) := by
  refine disjoint_left.mpr fun x hx hy => ?_
  obtain ⟨z,hD,hp,hq⟩ := offLines_D.dense.exists_mem_open
    (isOpen_interior.inter isOpen_interior) ⟨x, hx, hy⟩
  obtain ⟨k,hk,hlo⟩ := (interior_subset hq).2
  have hhi := mem_negative.mp (interior_subset hp) k hk
  have hne := re_ne_D ((gf_D (r (k:ZMod 9)) z).mpr hD) cr_mem
  rw [orbit_rot _ _ hk, ofReal_re] at hne
  exact hne (le_antisymm hhi hlo)

end Existence.Nine
