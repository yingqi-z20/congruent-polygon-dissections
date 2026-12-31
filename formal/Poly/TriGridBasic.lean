module

public import Poly.TriGridMesh

@[expose] public section

/-! Every nondegenerate triangle admits the h-by-h grid. Affine
transport of a translation or a half turn is still a rigid motion. -/

noncomputable section
namespace Poly.TriGrid
open Set Function Hepta Complex Boards

abbrev tri (a b c : ℂ) := convexHull ℝ ({a,b,c} : Set ℂ)

def stepMap (a b c : ℂ) : XY →ₗ[ℝ] ℂ where
  toFun p := p.1 • (b-a) + p.2 • (c-a)
  map_add' _ _ := by simp [add_smul]; abel
  map_smul' _ _ := by simp [smul_add,mul_assoc]

private theorem map_base (a b c : ℂ) : (IsometryEquiv.addLeft a) '' (stepMap a b c '' base) =
    tri a b c := by
  rw [base,sec_ref_triangle,LinearMap.image_convexHull,iso_hull]
  rw [image_image,image_insert_eq,image_insert_eq,image_singleton]
  simp [tri,stepMap]

/-- The only nondegeneracy condition is that the triangle has interior. -/
theorem coordinates {a b c : ℂ} (ht : (interior (tri a b c)).Nonempty) :
    ∃ e : XY ≃ᵃ[ℝ] ℂ, e 0 = a ∧ e (1,0) = b ∧ e (0,1) = c := by
  let L := stepMap a b c
  have h : (interior (L '' base)).Nonempty := by
    rw [← map_base,← iso_int] at ht
    obtain ⟨_,p,hp,_⟩ := ht
    exact ⟨p,hp⟩
  have ht' : (interior (↑L.range : Set ℂ)).Nonempty :=
    h.mono (interior_mono (image_subset_range _ _))
  have hs := LinearMap.range_eq_top.mp (L.range.eq_top_of_nonempty_interior' ht')
  have hi := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    equivRealProdCLM.symm.toLinearEquiv.finrank_eq).mpr hs
  refine ⟨(LinearEquiv.ofBijective L ⟨hi,hs⟩).toAffineEquiv.trans
    (AffineEquiv.constVAdd ℝ ℂ a),?_,?_,?_⟩
  · change a + L 0 = a
    rw [map_zero,add_zero]
  · change a + L (1,0) = b
    simp [L,stepMap]
  · change a + L (0,1) = c
    simp [L,stepMap]

theorem image_base {a b c : ℂ} {e : XY ≃ᵃ[ℝ] ℂ} (ha : e 0 = a)
    (hb : e (1,0) = b) (hc : e (0,1) = c) : e '' base = tri a b c := by
  rw [base,sec_ref_triangle]
  change e.toAffineMap '' _ = _
  rw [AffineMap.image_convexHull]
  change convexHull ℝ (e '' _) = _
  have ha' : e (0,0) = a := ha
  simp [tri,image_insert_eq,ha',hb,hc]

/-- A unit triangle scaled by the reciprocal of the grid size. -/
def shrink (h : ℕ) (P : Set ℂ) : Set ℂ := (fun z : ℂ => (h:ℂ)⁻¹ * z) '' P

theorem shrink_cell {P : Set ℂ} (hP : Cell P) {h : ℕ} (hh : 0 < h) : Cell (shrink h P) := by
  have hz : (h:ℂ)⁻¹ ≠ 0 := inv_ne_zero (by exact_mod_cast hh.ne')
  obtain ⟨⟨V,hV,rfl⟩,hi⟩ := hP
  let f := Homeomorph.mulLeft₀ _ hz
  exact ⟨⟨_,hV.image f,(LinearMap.mulLeft ℝ _).image_convexHull V⟩,by
    change (interior (f '' _)).Nonempty
    rw [← f.image_interior]
    exact hi.image f⟩

theorem shrink_tri (a b c : ℂ) (h : ℕ) :
    shrink h (tri a b c) = tri ((h:ℂ)⁻¹ * a) ((h:ℂ)⁻¹ * b) ((h:ℂ)⁻¹ * c) := by
  exact ((LinearMap.mulLeft ℝ ((h:ℂ)⁻¹)).image_convexHull {a,b,c}).trans
    (by simp [tri,image_insert_eq])

/-- Translation or a half turn. -/
def Parallel (f : Iso) : Prop := ∃ t : ℂ, (∀ z, f z = z+t) ∨ (∀ z, f z = -z+t)

def motion (e : XY ≃ᵃ[ℝ] ℂ) (h : ℕ) (q : Key) : Iso :=
  if q.upper then
    (IsometryEquiv.neg ℂ).trans (IsometryEquiv.addRight (e (pos h q 0) + (h:ℂ)⁻¹ * e 0))
  else IsometryEquiv.addRight (e (pos h q 0) - (h:ℂ)⁻¹ * e 0)

theorem parallel_motion (e : XY ≃ᵃ[ℝ] ℂ) (h : ℕ) (q : Key) : Parallel (motion e h q) := by
  unfold Parallel motion
  split
  · exact ⟨_,Or.inr (fun _ => rfl)⟩
  · exact ⟨_,Or.inl (fun _ => rfl)⟩

private theorem pos_affine (h : ℕ) (q : Key) (p : XY) :
    pos h q p = (if q.upper then -((h:ℝ)⁻¹ • p) else (h:ℝ)⁻¹ • p) + pos h q 0 := by
  cases e : q.upper <;> ext <;> simp [pos,e] <;> ring

private theorem motion_apply (e : XY ≃ᵃ[ℝ] ℂ) (h : ℕ) (q : Key) (p : XY) :
    motion e h q ((h:ℂ)⁻¹ * e p) = e (pos h q p) := by
  have hs (v a : XY) : e (v+a) = e.linear v + e a := e.map_vadd a v
  have hp : e p = e.linear p + e 0 := by simpa only [add_zero] using hs p 0
  rw [pos_affine,hs]
  cases he : q.upper <;> simp only [motion,he,Bool.false_eq_true,↓reduceIte,
    IsometryEquiv.trans_apply,IsometryEquiv.neg_apply,IsometryEquiv.addRight_apply,map_neg,
    map_smul,real_smul,ofReal_inv,ofReal_natCast] <;>
    rw [hp] <;> ring

theorem triangle_cell {a b c : ℂ} (ht : (interior (tri a b c)).Nonempty) :
    Cell (tri a b c) :=
  ⟨⟨_,((finite_singleton c).insert b).insert a,rfl⟩,ht⟩

theorem from_chart (e : XY ≃ᵃ[ℝ] ℂ) {h : ℕ} (hh : 0 < h) :
    Tiling (e '' base) (fun g : Index h => motion e h (key g ()) '' shrink h (e '' base)) := by
  let : NeZero h := ⟨hh.ne'⟩
  simp_rw [shrink,image_image,motion_apply]
  simpa only [image_image] using grid h e

/-- The h² small triangles are all moved by translations and half turns.
The prototype is exactly the original triangle scaled by 1/h. -/
theorem tile_triangle {a b c : ℂ} (ht : (interior (tri a b c)).Nonempty)
    {h : ℕ} (hh : 0 < h) :
    ∃ f : Fin (h^2) → Iso, (∀ i, Parallel (f i)) ∧
      Tiling (tri a b c) (fun i => f i '' shrink h (tri a b c)) := by
  obtain ⟨e,ha,hb,hc⟩ := coordinates ht
  let r := (Fintype.equivFinOfCardEq
    (show Fintype.card (Index h) = h^2 by simp [Index,pow_two])).symm
  refine ⟨fun i => motion e h (key (r i) ()),fun _ => parallel_motion _ _ _,?_⟩
  rw [← image_base ha hb hc]
  exact (from_chart e hh).reindex r

end Poly.TriGrid
