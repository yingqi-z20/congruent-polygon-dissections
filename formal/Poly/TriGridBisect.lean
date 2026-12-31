module

public import Poly.TriGridBasic

@[expose] public section

/-! Bisection on a fixed median. When a symmetry fixes the apex and
exchanges the two base vertices, the two halves are congruent. -/

noncomputable section
namespace Poly.TriGrid
open Set Hepta Complex Boards
open scoped ComplexConjugate

private theorem false_face :
    Fundamental.face false = convexHull ℝ ({(0,0), (1,0), (1/2,1/2)} : Set XY) := by
  change Fan.half = _
  rw [Fan.half_slice, Fan.slice_hull (by norm_num), Set.insert_comm]

private theorem true_face :
    Fundamental.face true = convexHull ℝ ({(0,0), (0,1), (1/2,1/2)} : Set XY) := by
  let L := LinearEquiv.prodComm ℝ ℝ ℝ
  have he : Fundamental.face true = L.toLinearMap '' Fundamental.face false := by
    ext p
    constructor
    · intro h
      exact ⟨p.swap,h,rfl⟩
    · rintro ⟨q,hq,rfl⟩
      exact hq
  rw [he,false_face,LinearMap.image_convexHull,image_insert_eq,image_insert_eq,image_singleton]
  rfl

def select (g : Iso) (b : Bool) := if b then g else IsometryEquiv.refl ℂ

/-- The symmetry sends the first closed half triangle exactly to the other
one, and both have nonempty interior. -/
theorem halves_tile {a b c : ℂ} (ht : (interior (tri a b c)).Nonempty) (g : Iso)
    (ha : g a = a) (hb : g b = c) (hc : g c = b) :
    (interior (tri a b (midpoint ℝ b c))).Nonempty ∧
    Tiling (tri a b c) (fun k : Bool => select g k '' tri a b (midpoint ℝ b c)) := by
  obtain ⟨e,ea,eb,ec⟩ := coordinates ht
  have ea' : e (0,0) = a := ea
  have em : e (1/2,1/2) = midpoint ℝ b c := by
    rw [← eb,← ec,← e.map_midpoint]
    congr 1
    rw [midpoint_eq_smul_add]
    ext <;> simp [one_div]
  have he : e '' Fundamental.face false = tri a b (midpoint ℝ b c) := by
    rw [false_face]
    change e.toAffineMap '' _ = _
    rw [AffineMap.image_convexHull]
    change convexHull ℝ (e '' _) = _
    rw [image_insert_eq,image_insert_eq,image_singleton,ea',eb,em]
  have hmap (k : Bool) :
      select g k '' tri a b (midpoint ℝ b c) = e '' Fundamental.face k := by
    cases k
    · rw [he]
      exact image_id _
    · change g '' _ = _
      rw [true_face]
      change _ = e.toAffineMap '' _
      rw [AffineMap.image_convexHull]
      change _ = convexHull ℝ (e '' _)
      rw [tri,iso_hull,image_insert_eq,image_insert_eq,image_singleton,ha,hb,
        g.map_midpoint,hb,hc,midpoint_comm, image_insert_eq,image_insert_eq,image_singleton,
        ea',ec,em]
  constructor
  · rw [← he]
    let u := e.toContinuousAffineEquiv.toHomeomorph
    change (interior (u '' Fan.half)).Nonempty
    rw [← u.image_interior, Fan.half_slice]
    exact (Fan.slice_thick (by norm_num)).image _
  · simp_rw [hmap]
    constructor
    · rw [← image_iUnion,Fundamental.face_cover]
      exact image_base ea eb ec
    · intro i j hij
      let u := e.toContinuousAffineEquiv.toHomeomorph
      change Disjoint (interior (u '' _)) (interior (u '' _))
      rw [← u.image_interior,← u.image_interior,disjoint_image_iff u.injective]
      exact Fundamental.face_apart hij

/-- Apply a dissection of the prototype inside every one of its copies. -/
theorem refine {ι κ : Type*} {T P Q : Set ℂ} {g : ι → Iso} {f : κ → Iso}
    (hT : Tiling T (fun i => g i '' P)) (hP : Tiling P (fun j => f j '' Q)) :
    Tiling T (fun ij : ι × κ => ((f ij.2).trans (g ij.1)) '' Q) := by
  have h := hT.bind (B := fun i j => g i '' (f j '' Q)) (fun i => hP.image (g i))
  simp only [image_image] at h
  exact h

/-- For a unit vector u the four allowed linear parts are the identity,
negation, reflection in the u-axis and reflection in the perpendicular.
In complex coordinates the two reflections are ± u² times conjugation. -/
def Axes (u : ℂ) (f : Iso) : Prop :=
  Parallel f ∨ ∃ t : ℂ, (∀ z, f z = u^2 * conj z + t) ∨ (∀ z, f z = -(u^2 * conj z) + t)

theorem axes_select {g f : Iso} {u : ℂ} (hg : ∀ z, g z = u^2 * conj z + g 0)
    (hf : Parallel f) (b : Bool) : Axes u (f.trans (select g b)) := by
  cases b
  · exact Or.inl hf
  right
  obtain ⟨t,h|h⟩ := hf
  · refine ⟨u^2 * conj t + g 0,Or.inl ?_⟩
    intro z
    change g (f z) = _
    rw [h,hg,map_add]
    ring
  · refine ⟨u^2 * conj t + g 0,Or.inr ?_⟩
    intro z
    change g (f z) = _
    rw [h,hg,map_add,map_neg]
    ring

/-- In an isosceles triangle, reflect a grid of one half into the other.
All the resulting small triangles have a side parallel to the median. -/
theorem tile_isosceles {a b c : ℂ} (ht : (interior (tri a b c)).Nonempty) {u : ℂ} (g : Iso)
    (hg : ∀ z, g z = u^2 * conj z + g 0) (ha : g a = a) (hb : g b = c) (hc : g c = b)
    {h : ℕ} (hh : 0 < h) :
    Cell (shrink h (tri a b (midpoint ℝ b c))) ∧
    ∃ f : Fin (2*h^2) → Iso, (∀ i, Axes u (f i)) ∧
      Tiling (tri a b c) (fun i => f i '' shrink h (tri a b (midpoint ℝ b c))) := by
  obtain ⟨hw,hT⟩ := halves_tile ht g ha hb hc
  obtain ⟨f,hf,hP⟩ := tile_triangle hw hh
  let r := (Fintype.equivFinOfCardEq
    (show Fintype.card (Bool × Fin (h^2)) = 2*h^2 by simp)).symm
  exact ⟨shrink_cell (triangle_cell hw) hh,
    fun i => (f (r i).2).trans (select g (r i).1),fun i => axes_select hg (hf _) _,
    (refine hT hP).reindex r⟩

end Poly.TriGrid
