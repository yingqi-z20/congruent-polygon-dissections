module

public import Poly.WindingTileFrame
public import Poly.WindingTile
public import Poly.WindingRing
public import Poly.WindingData
public import Poly.WindingBalance
public import Poly.Scaling

@[expose] public section

/-! Geometry of a checked ten- or twelve-sided certificate. In particular
the triangles retain their groupings: each listed motion acts on the
whole prototype, and a reflection just reverses the vertex order. -/

noncomputable section
namespace Poly.Winding
open Set Hepta Complex
open scoped ComplexConjugate

variable {n : ℕ}

def Face.shape (u : Face) (n : ℕ) : Set ℂ := tri (val n u.a) (val n u.b) (val n u.c)

def Face.area2 (u : Face) (n : ℕ) : ℝ :=
  det (val n u.b - val n u.a) (val n u.c - val n u.a)

def Motion.iso (g : Motion) (n : ℕ) : Iso :=
  let u : Circle := ⟨root n ^ g.j, by
    change root n ^ g.j ∈ Metric.sphere (0:ℂ) 1
    rw [Metric.mem_sphere,dist_zero_right,norm_pow,root,cis_norm,one_pow]⟩
  let r := (rotation u).toIsometryEquiv
  (if g.reflect then conjLIE.toIsometryEquiv.trans r else r).trans
    (IsometryEquiv.addRight (val n g.t))

theorem Motion.iso_apply (g : Motion) (n : ℕ) (z : ℂ) :
    g.iso n z = root n ^ g.j * (if g.reflect then conj z else z) + val n g.t := by
  unfold Motion.iso
  split <;> rfl

theorem Motion.iso_val (g : Motion) (hn : n = 10 ∨ n = 12) (p : V) :
    g.iso n (val n p) = val n (g.act n p) := by
  rw [iso_apply,act,val_add,val_turn hn]
  split <;> simp only [val_flip hn]

theorem Motion.iso_shape (g : Motion) (hn : n = 10 ∨ n = 12) (u : Face) :
    g.iso n '' u.shape n = (g.applyFace n u).shape n := by
  rw [Face.shape,tri,iso_hull,image_insert_eq,image_insert_eq,image_singleton,
    g.iso_val hn,g.iso_val hn,g.iso_val hn]
  cases he : g.reflect <;> simp only [applyFace,he,Bool.false_eq_true,↓reduceIte,
    Face.shape,Face.rev,tri]
  congr 1
  ext z
  simp only [mem_insert_iff,mem_singleton_iff]
  tauto

namespace Diagram

def scale (D : Diagram) := val D.n D.seed

def prototype (D : Diagram) : Set ℂ := ⋃ i : Fin D.t, (D.base i.val).shape D.n

def motion (D : Diagram) (g : Fin D.k) := (D.pose g.val).iso D.n

/-- The certified vertices expressed in the coordinates of the unit frame. -/
def unitTriangle (D : Diagram) (i : Fin D.t) : Set ℂ :=
  let u := D.base i.val
  tri (D.scale⁻¹ * val D.n u.a) (D.scale⁻¹ * val D.n u.b) (D.scale⁻¹ * val D.n u.c)

namespace Verified
variable {D : Diagram} (h : D.Verified)
include h

theorem n_ge : 3 ≤ D.n := by have := h.arms; omega

theorem base_pos (i : Fin D.t) : 0 < (D.base i.val).area2 D.n :=
  positive_spec h.arms (h.baseValid.at_lt i.isLt)

theorem placed_pos (g : Fin D.k) (i : Fin D.t) : 0 < (D.placed g.val i.val).area2 D.n := by
  rw [← D.face_at g i]
  have hi : g.val*D.t+i.val < D.count :=
    lt_of_lt_of_le (index_lt _ _ g i) (Nat.le_add_right _ _)
  exact positive_spec h.arms (h.positive.at_lt hi)

theorem outer_pos (j : Fin D.n) : 0 < (D.outer j.val).area2 D.n := by
  have he : D.face (D.k*D.t+j.val) = D.outer j.val := by
    rw [face,ite_eq_right (not_lt.mpr (Nat.le_add_right _ _)),Nat.add_sub_cancel_left]
  rw [← he]
  exact positive_spec h.arms (h.positive.at_lt (Nat.add_lt_add_left j.isLt _))

theorem scale_ne : D.scale ≠ 0 := by
  intro he
  have hp := h.outer_pos ⟨0,by have := h.n_ge; omega⟩
  unfold scale at he
  simp [outer,Face.area2,val_turn h.arms,he,det] at hp

theorem outer_tiling : Tiling (frame D.n D.scale)
    (fun j : Fin D.n => (D.outer j.val).shape D.n) := by
  have he (j : Fin D.n) : (D.outer j.val).shape D.n =
      tri 0 (D.scale*root D.n^j.val) (D.scale*root D.n^(j.val+1)) := by
    simp only [outer,Face.shape,scale,val_zero,val_turn h.arms,mul_comm]
  simp_rw [he]
  exact frame_fan h.n_ge h.scale_ne

theorem base_cell (i : Fin D.t) : Cell ((D.base i.val).shape D.n) := tri_cell (h.base_pos i)

theorem shape : Region D.prototype := region_iUnion fun i => region_cell (h.base_cell i)

theorem thick : (interior D.prototype).Nonempty := by
  let i : Fin D.t := ⟨0,h.present⟩
  exact (h.base_cell i).thick.mono (interior_mono
    (subset_iUnion (fun j : Fin D.t => (D.base j.val).shape D.n) i))

theorem placed_shape (g : Fin D.k) (i : Fin D.t) :
    D.motion g '' (D.base i.val).shape D.n = (D.placed g.val i.val).shape D.n :=
  (D.pose g.val).iso_shape h.arms _

/-- Every positioned triangle occurs exactly once, with common boundaries allowed. -/
theorem fine : Tiling (frame D.n D.scale)
    (fun gi : Fin D.k × Fin D.t => (D.placed gi.1.val gi.2.val).shape D.n) := by
  apply flat
    (fun gi : Fin D.k × Fin D.t => val D.n (D.placed gi.1.val gi.2.val).a)
    (fun gi => val D.n (D.placed gi.1.val gi.2.val).b)
    (fun gi => val D.n (D.placed gi.1.val gi.2.val).c)
    (fun j : Fin D.n => val D.n (D.outer j.val).a)
    (fun j => val D.n (D.outer j.val).b)
    (fun j => val D.n (D.outer j.val).c)
    (fun gi => h.placed_pos gi.1 gi.2) h.outer_pos h.outer_tiling
  intro z
  rw [Fintype.sum_prod_type]
  exact h.balanced z

/-- The original prototype and actual complex motions tile the scaled frame. -/
theorem tiling : Tiling (frame D.n D.scale) (fun g => D.motion g '' D.prototype) := by
  simp_rw [prototype,image_iUnion,h.placed_shape]
  exact Tiling.group
    (B := fun (g : Fin D.k) (i : Fin D.t) => (D.placed g.val i.val).shape D.n) h.fine
    (fun g i => (tri_cell (h.placed_pos g i)).body.closed)

theorem nonempty : Nonempty (Fin D.k) := by
  have hz : 0 ∈ frame D.n D.scale := (frame_fan h.n_ge h.scale_ne).sub
    ⟨0,by have := h.n_ge; omega⟩ (subset_convexHull ℝ _ (by simp))
  rw [← h.tiling.cover] at hz
  obtain ⟨g,_⟩ := mem_iUnion.mp hz
  exact ⟨g⟩

/-- The prototype has exactly the indicated number of nonoverlapping triangles. -/
theorem prototype_tiling : Tiling D.prototype (fun i : Fin D.t => (D.base i.val).shape D.n) := by
  obtain ⟨g⟩ := h.nonempty
  refine ⟨rfl,?_⟩
  intro i j hij
  have hh := h.fine.apart
    (show (g,i) ≠ (g,j) from fun e => hij (congrArg Prod.snd e))
  change Disjoint (interior ((D.placed g.val i.val).shape D.n))
    (interior ((D.placed g.val j.val).shape D.n)) at hh
  rwa [← h.placed_shape,← h.placed_shape,← iso_int,← iso_int,
    disjoint_image_iff (D.motion g).injective] at hh

/-- Normalize the prototype and conjugate each listed isometry by the same similarity. -/
def dissection : Dissection D.n D.k := by
  let u := Homeomorph.mulLeft₀ D.scale h.scale_ne
  have ht := h.tiling.homeo u.symm
  have he : u.symm '' frame D.n D.scale = frame D.n 1 := by
    rw [← scale_frame D.n h.scale_ne]
    exact u.toEquiv.symm_image_image _
  have hf (g : Fin D.k) : u.symm '' (D.motion g '' D.prototype) =
      scaledIso h.scale_ne (D.motion g) '' (u.symm '' D.prototype) := by
    rw [image_image,image_image]
    apply image_congr
    intro z _
    change _ = u.symm (D.motion g (u (u.symm z)))
    rw [u.apply_symm_apply]
  rw [he] at ht
  simp_rw [hf] at ht
  refine ⟨u.symm '' D.prototype, fun g => scaledIso h.scale_ne (D.motion g),
    scale_region h.shape (inv_ne_zero h.scale_ne), ?_, ht.cover, ht.apart⟩
  rw [← u.symm.image_interior]
  exact h.thick.image _

/-- On the unit frame the triangle coordinates can still be read off directly. -/
theorem unit_triangles : Tiling h.dissection.P D.unitTriangle ∧
    ∀ i, (interior (D.unitTriangle i)).Nonempty := by
  let u := Homeomorph.mulLeft₀ D.scale h.scale_ne
  have he (i : Fin D.t) : D.unitTriangle i = u.symm '' (D.base i.val).shape D.n := by
    change _ = LinearMap.mulLeft ℝ D.scale⁻¹ '' (D.base i.val).shape D.n
    rw [Face.shape,tri,LinearMap.image_convexHull,image_insert_eq,image_insert_eq,image_singleton]
    rfl
  constructor
  · have ht := h.prototype_tiling.homeo u.symm
    simp_rw [← he] at ht
    exact ht
  · intro i
    rw [he,← u.symm.image_interior]
    exact (h.base_cell i).thick.image _

/-- A coordinate-independent statement retaining the exact number of triangles. -/
theorem splits_triangles :
    ∃ (E : Dissection D.n D.k) (C : Fin D.t → Set ℂ), Tiling E.P C ∧
      ∀ i, (interior (C i)).Nonempty ∧ ∃ x y z : ℂ, C i = convexHull ℝ {x,y,z} := by
  obtain ⟨ht,hi⟩ := h.unit_triangles
  exact ⟨h.dissection,D.unitTriangle,ht,fun i => ⟨hi i,_,_,_,rfl⟩⟩

/-- The integer checks imply a congruent dissection of the unit frame. -/
theorem splits : Splits D.n D.k := ⟨h.dissection⟩

end Verified
end Diagram
end Poly.Winding
