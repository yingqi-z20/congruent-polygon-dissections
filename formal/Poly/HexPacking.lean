module

public import Poly.HexGridBoard
public import Poly.HexGridRealize
public import Poly.HexPlaneRect
public import Poly.Euclidean

@[expose] public section

/-!
# Arbitrary assemblies of unit equilateral triangles

The packed certificates below are optional. The geometric argument also
applies to infinite families given by formulas for the poses and sites.
All components of each piece move by the same plane isometry.
-/

noncomputable section
namespace Poly.HexPacking
open Set Hepta HexPlane HexGrid

variable {ι κ : Type} {s k : ℕ} {tile : κ → Site} {pose : ι → Pose}

/-- A valid site is the image of the unit sector by a grid motion. -/
theorem unit_at {p : Site} (hp : valid p) :
    ∃ m : Pose, motion m '' sec 6 0 = triangle p := by
  have he : ∃ m, act m (prot 0) = p := by
    rcases p with ⟨x,y⟩
    unfold valid at hp
    by_cases h : x % 3 = 1
    · exact ⟨⟨0,x/3,y/3⟩,by simp [act,lin,prot]; omega⟩
    · exact ⟨⟨1,x/3+1,y/3+1⟩,by simp [act,lin,prot]; omega⟩
  obtain ⟨m,rfl⟩ := he
  exact ⟨m, by rw [← HexRigid.triangle_zero, motion_triangle _ (prot_valid 0)]⟩

def site (tile : κ → Site) (pose : ι → Pose) (u : ι × κ) : Site :=
  act (pose u.1) (tile u.2)

/-- The finite combinatorial hypotheses. Equality of sizes upgrades the
injection to an exact cover. -/
structure Fits (s : ℕ) (tile : κ → Site) (pose : ι → Pose) : Prop where
  legal : ∀ j, valid (tile j)
  inside : ∀ u, board s (site tile pose u)
  inj : Function.Injective (site tile pose)

namespace Fits
variable [Fintype ι] [Fintype κ] (h : Fits s tile pose)
include h

theorem indices (hc : Fintype.card ι * Fintype.card κ = 6 * s^2) :
    ∃ e : (ι × κ) ≃ {p : Site // board s p}, ∀ u, (e u).val = site tile pose u := by
  let C := chartEquiv s
  let f (u : ι × κ) : {p : Site // board s p} := ⟨site tile pose u, h.inside u⟩
  let g := C.symm ∘ f
  have hi : Function.Injective g := fun _ _ he =>
    h.inj (congrArg Subtype.val (C.symm.injective he))
  have hb : Function.Bijective g := (Fintype.bijective_iff_injective_and_card g).mpr
    ⟨hi, by rw [Fintype.card_prod, chart_size, hc]⟩
  refine ⟨(Equiv.ofBijective g hb).trans C, fun u => ?_⟩
  exact congrArg Subtype.val (C.apply_symm_apply (f u))

theorem fine (hs : 0 < s) (hc : Fintype.card ι * Fintype.card κ = 6 * s^2) :
    Tiling (frame 6 s) (fun u : ι × κ => motion (pose u.1) '' triangle (tile u.2)) := by
  obtain ⟨e,he⟩ := h.indices hc
  have hg := (triangular_tiling s hs).reindex e
  rw [← H_frame hs]
  have eq (u : ι × κ) : motion (pose u.1) '' triangle (tile u.2) = triangle (e u).val := by
    rw [motion_triangle _ (h.legal _), he]
    rfl
  simp_rw [eq]
  exact hg

theorem tiling (hs : 0 < s) (hc : Fintype.card ι * Fintype.card κ = 6 * s^2) :
    Tiling (frame 6 s) (fun i => motion (pose i) '' (⋃ j, triangle (tile j))) := by
  simp_rw [image_iUnion]
  exact Tiling.group (B := fun i j => motion (pose i) '' triangle (tile j))
    (h.fine hs hc) fun i j => by
      rw [motion_triangle _ (h.legal _)]
      exact triangle_closed _

theorem witness (hs : 0 < s) (hk : Fintype.card ι = k)
    (hc : k * Fintype.card κ = 6 * s^2) :
    ∃ D : Dissection 6 k, D.P = shrink s (⋃ j, triangle (tile j)) := by
  have hp : 0 < k * Fintype.card κ := hc ▸ (by positivity : 0 < 6 * s^2)
  have hκ : 0 < Fintype.card κ := Nat.pos_of_mul_pos_left hp
  obtain ⟨j⟩ := Fintype.card_pos_iff.mp hκ
  choose f hf using fun j => unit_at (h.legal j)
  have H := sector_cell (by decide : 3 ≤ 6) 0
  have hR (a : κ) : Region (triangle (tile a)) := hf a ▸ (region_cell H).image (motion (f a))
  have hT : (interior (triangle (tile j))).Nonempty := by
    rw [← hf, ← iso_int]
    exact H.thick.image _
  let P := ⋃ j, triangle (tile j)
  have ho : Tiling (HexPlane.H s) (fun i => motion (pose i) '' P) := by
    rw [H_frame hs]
    exact h.tiling hs (by rw [hk,hc])
  have hs' : (0 : ℝ) < s := by exact_mod_cast hs
  have hn : ((s : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hs'.ne'
  obtain ⟨g,hg⟩ := shrink_tiling hs' ho
  rw [shrink_H hs'] at hg
  have hP : Region (shrink s P) := scale_region (region_iUnion hR) (inv_ne_zero hn)
  have hI : (interior (shrink s P)).Nonempty := by
    let u := (Homeomorph.mulLeft₀ ((s:ℝ):ℂ) hn).symm
    change (interior (u '' P)).Nonempty
    rw [← u.image_interior]
    exact (hT.mono (interior_mono (subset_iUnion _ j))).image _
  let e := (Fintype.equivFinOfCardEq hk).symm
  exact ⟨⟨_,fun i => g (e i),hP,hI,(hg.reindex e).cover,(hg.reindex e).apart⟩,rfl⟩

theorem splits (hs : 0 < s) (hk : Fintype.card ι = k)
    (hc : k * Fintype.card κ = 6 * s^2) : Splits 6 k :=
  ⟨(h.witness hs hk hc).choose⟩

end Fits
end Poly.HexPacking
