module

public import Poly.Tiling

@[expose] public section

/-! Transport a dissection between similar frames. The change of scale
is applied to the entire problem and conjugates each rigid motion. -/
noncomputable section
namespace Poly
open Set Hepta

theorem scale_frame (n : ℕ) {s : ℂ} (hs : s ≠ 0) :
    (fun z : ℂ => s * z) '' frame n 1 = frame n s := by
  have e : (fun z : ℂ => s*z) '' crown n 1 = crown n s := by
    ext y
    simp only [mem_image, crown, mem_ofPred_eq, one_pow]
    constructor
    · rintro ⟨z,hz,rfl⟩
      rw [mul_pow, hz, mul_one]
    · intro hy
      exact ⟨y/s, by rw [div_pow, hy, div_self (pow_ne_zero n hs)], mul_div_cancel₀ _ hs⟩
  exact ((LinearMap.mulLeft ℝ s).image_convexHull (crown n 1)).trans
    (congrArg (convexHull ℝ) e)

theorem scale_region {P : Set ℂ} (h : Region P) {s : ℂ} (hs : s ≠ 0) :
    Region ((fun z : ℂ => s * z) '' P) := by
  let u := Homeomorph.mulLeft₀ s hs
  obtain ⟨K,hf,hk,rfl⟩ := h
  refine ⟨_,hf.image (Set.image u),?_,image_sUnion⟩
  rintro _ ⟨C,hc,rfl⟩
  obtain ⟨⟨V,hV,rfl⟩,hi⟩ := hk C hc
  exact ⟨⟨_,hV.image u,(LinearMap.mulLeft ℝ s).image_convexHull V⟩,
    by rw [← u.image_interior]; exact hi.image _⟩

def scaledIso {s : ℂ} (hs : s ≠ 0) (f : Iso) : Iso :=
  let h := (Homeomorph.mulLeft₀ s hs).toEquiv
  ⟨(h.trans f.toEquiv).trans h.symm, isometry_iff_dist_eq.mpr <| by
    intro x y
    change dist (s⁻¹ * f (s*x)) (s⁻¹ * f (s*y)) = dist x y
    rw [dist_eq_norm, ← mul_sub, norm_mul, ← dist_eq_norm, f.dist_eq, dist_eq_norm,
      ← mul_sub, norm_mul, norm_inv, inv_mul_cancel_left₀ (norm_ne_zero_iff.mpr hs),
      dist_eq_norm]⟩

theorem splits_of_scaled {ι : Type*} {n k : ℕ} [Fintype ι] {P : Set ℂ} {s : ℂ} (hs : s ≠ 0)
    (f : ι → Iso) (hp : Region P) (ht : (interior P).Nonempty)
    (h : Tiling (frame n s) (fun i => f i '' P))
    (hk : Fintype.card ι = k) : Splits n k := by
  let u := Homeomorph.mulLeft₀ s hs
  have hP : Region (u.symm '' P) := scale_region hp (inv_ne_zero hs)
  have hT : (interior (u.symm '' P)).Nonempty := by
    rw [← u.symm.image_interior]
    exact ht.image _
  apply splits_of_tiling (fun i => scaledIso hs (f i)) hP hT _ hk
  have h' := h.homeo u.symm
  have he : u.symm '' frame n s = frame n 1 := by
    rw [← scale_frame n hs]
    exact u.toEquiv.symm_image_image _
  rw [he] at h'
  have hf (i : ι) : scaledIso hs (f i) '' (u.symm '' P) = u.symm '' (f i '' P) := by
    rw [image_image, image_image]
    apply image_congr
    intro z _
    change u.symm (f i (u (u.symm z))) = _
    rw [u.apply_symm_apply]
  simp_rw [hf]
  exact h'

end Poly
