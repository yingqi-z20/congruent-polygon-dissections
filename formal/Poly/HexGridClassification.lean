module

public import Poly.HexGridCorner
public import Poly.HexGridRigid

@[expose] public section

/-! Fixed six-cell tile, without normalizing the placement of the large
hexagon or assuming that the index type of the tiling is finite. -/

noncomputable section
namespace Poly
open Set Hepta

variable {ι : Type*} {T A : Set ℂ}

/-- Cover a compact board by finitely many balls with the inradius of a
single tile. Each tile interior contains a different ball centre. -/
theorem Tiling.finite_iso {f : ι → Iso} (h : Tiling T (fun i => f i '' A))
    (hc : IsCompact T) (ha : (interior A).Nonempty) : Finite ι := by
  obtain ⟨z,hz⟩ := ha
  obtain ⟨r,hr,hs⟩ := Metric.isOpen_iff.mp isOpen_interior z hz
  obtain ⟨C,_,hf,hC⟩ := hc.finite_cover_balls hr
  let _ := hf.to_subtype
  have get (i) : ∃ x : C, x.val ∈ interior (f i '' A) := by
    obtain ⟨x,hx,hix⟩ := mem_iUnion₂.mp (hC (h.sub i ⟨z,interior_subset hz,rfl⟩))
    have hx' : x ∈ Metric.ball (f i z) r := Metric.mem_ball'.mpr (Metric.mem_ball.mp hix)
    rw [← (f i).image_ball] at hx'
    rw [← iso_int]
    exact ⟨⟨x,hx⟩,image_mono hs hx'⟩
  choose g hg using get
  refine Finite.of_injective g ?_
  intro i j he
  by_contra hij
  exact disjoint_left.mp (h.apart hij) (hg i) (he.symm ▸ hg j)

namespace HexRigid
open HexPlane HexStrip

theorem H_frame_real {s : ℝ} (hs : 0 < s) : H s = frame 6 s := by
  rw [← H_scale hs,H_one]
  exact scale_frame _ (by exact_mod_cast hs.ne')

private theorem move_copies {f : ι → Iso} (h : Tiling T (fun i => f i '' A)) (g : Iso) :
    Tiling (g '' T) (fun i => (f i).trans g '' A) := by
  have h' := h.image g
  simp_rw [image_image] at h'
  exact h'

/-- Classification for a regular hexagon of side s placed by any rigid
motion g. The equivalence on the right forces the family to be finite. -/
theorem fixed_copies_iff {s : ℝ} (hs : 0 < s) (g : Iso) (ι : Type*) :
    (∃ f : ι → Iso, Tiling (g '' frame 6 s) (fun i => f i '' P E)) ↔
      ∃ n : ℕ, s = (n:ℝ) ∧ n ≠ 1 ∧ n ≠ 4 ∧ Nonempty (ι ≃ Fin (n^2)) := by
  rw [← H_frame_real hs]
  constructor
  · rintro ⟨f,h⟩
    have hc : IsCompact (H s) := by
      rw [← H_scale hs,H_one]
      exact ((crown_finite (by decide : 0 < 6)).isCompact_convexHull ℝ).image
        (continuous_const.mul continuous_id)
    have ht : (interior (P E)).Nonempty :=
      (valid_thick (HexGrid.prot_valid 0)).mono (interior_mono (proto_tiling.sub 0))
    have h' := move_copies h g.symm
    have hg : g.symm '' (g '' H s) = H s := g.toEquiv.symm_image_image _
    rw [hg] at h'
    let _ : Finite ι := h'.finite_iso hc ht
    let _ := Fintype.ofFinite ι
    obtain ⟨n,hn,h1,h4,hcard⟩ := (fixed_hexagon_iff hs (Fintype.card ι)).mp
      ⟨_,h'.reindex (Fintype.equivFin ι).symm⟩
    exact ⟨n,hn,h1,h4,⟨(Fintype.equivFin ι).trans (finCongr hcard)⟩⟩
  · rintro ⟨n,hn,h1,h4,⟨e⟩⟩
    obtain ⟨f,hf⟩ := (fixed_hexagon_iff hs (n^2)).mpr ⟨n,hn,h1,h4,rfl⟩
    exact ⟨_,(move_copies hf g).reindex e⟩

/-- The fixed prototype tiles the regular hexagon precisely at positive
integral side lengths other than one and four. -/
theorem fixed_frame_iff {s : ℝ} (hs : 0 < s) :
    (∃ (k : ℕ) (f : Fin k → Iso), Tiling (frame 6 s) (fun i => f i '' P E)) ↔
      ∃ n : ℕ, s = (n:ℝ) ∧ n ≠ 1 ∧ n ≠ 4 := by
  rw [← H_frame_real hs]
  constructor
  · rintro ⟨k,h⟩
    obtain ⟨n,hn,h1,h4,_⟩ := (fixed_hexagon_iff hs k).mp h
    exact ⟨n,hn,h1,h4⟩
  · rintro ⟨n,hn,h1,h4⟩
    exact ⟨n^2,(fixed_hexagon_iff hs _).mpr ⟨n,hn,h1,h4,rfl⟩⟩

end HexRigid
end Poly
