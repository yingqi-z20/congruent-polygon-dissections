module

public import Rounding.Assembly

/-! Conjugating every placement by the same change of scale preserves
congruence, even when some placements reverse orientation. -/
@[expose] public section
noncomputable section
namespace Rounding.Tiling
open Set
variable {ι : Type} {A Q : Set ℂ} {f : ι → ℂ ≃ᵢ ℂ} {a : ℝ}

def dilate (a : ℝ) (U : Set ℂ) : Set ℂ := (fun x => a • x) '' U

theorem dilate_interior (ha : a ≠ 0) (U : Set ℂ) :
    interior (dilate a U) = dilate a (interior U) :=
  ((Homeomorph.smulOfNeZero a ha).image_interior U).symm

theorem Polygons.dilate (h : Polygons Q) (ha : a ≠ 0) : Polygons (dilate a Q) := by
  obtain ⟨K,hK,hc,rfl⟩ := h
  refine ⟨dilate a '' K,hK.image _,?_,image_sUnion⟩
  rintro _ ⟨C,hC,rfl⟩
  obtain ⟨⟨V,hV,rfl⟩,hi⟩ := hc C hC
  refine ⟨⟨dilate a V,hV.image _,?_⟩,?_⟩
  · exact (LinearEquiv.smulOfNeZero ℝ ℂ a ha).toLinearMap.image_convexHull V
  · rw [dilate_interior ha]
    exact hi.image _

def resize (ha : a ≠ 0) (u : ℂ ≃ᵢ ℂ) : ℂ ≃ᵢ ℂ where
  toEquiv := let s := (Homeomorph.smulOfNeZero (α := ℂ) a ha).toEquiv
             (s.symm.trans u.toEquiv).trans s
  isometry_toFun := by
    apply isometry_iff_dist_eq.mpr
    intro x y
    change dist (a • u (a⁻¹ • x)) (a • u (a⁻¹ • y)) = dist x y
    rw [dist_smul₀,u.dist_eq,dist_smul₀,← mul_assoc,norm_inv,mul_inv_cancel₀ (norm_ne_zero_iff.mpr ha),one_mul]

theorem resize_smul (ha : a ≠ 0) (u : ℂ ≃ᵢ ℂ) (x : ℂ) :
    resize ha u (a • x) = a • u x := by
  change a • u (a⁻¹ • a • x) = _
  rw [inv_smul_smul₀ ha]

theorem Tiles.rescaled (h : Tiles A Q f) (ha : a ≠ 0) :
    Tiles (dilate a A) (dilate a Q) (resize ha ∘ f) := by
  have hi (i : ι) : (resize ha ∘ f) i '' dilate a Q = dilate a (f i '' Q) := by
    unfold dilate
    rw [image_image,image_image]
    exact image_congr fun x _ => resize_smul ha _ _
  refine ⟨h.polygons.dilate ha,?_,?_,?_⟩
  · simp_rw [hi]
    exact image_iUnion.symm.trans (congrArg (dilate a) h.cover)
  · intro i j hij
    rw [hi,hi,dilate_interior ha,dilate_interior ha]
    exact disjoint_image_of_injective (Homeomorph.smulOfNeZero a ha).injective (h.disjoint hij)
  · intro hp
    rw [dilate_interior ha] at hp ⊢
    exact (h.solid (image_nonempty.mp hp)).image _

theorem Tiles.normalize (h : Tiles (dilate a A) Q f) (ha : a ≠ 0) :
    Tiles A (dilate a⁻¹ Q) (resize (inv_ne_zero ha) ∘ f) := by
  have hu : dilate a⁻¹ (dilate a A) = A := by
    unfold dilate
    rw [image_image]
    simp only [inv_smul_smul₀ ha,Set.image_id']
  exact hu ▸ h.rescaled (inv_ne_zero ha)

end Rounding.Tiling
