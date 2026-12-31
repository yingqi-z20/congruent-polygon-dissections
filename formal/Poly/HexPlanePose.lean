module

public import Poly.HexPlaneGrid

@[expose] public section

/-!
# Realizing the integer placements by plane isometries

The action on all points of each closed cell is checked. Equality just
at the scaled centroids would not suffice to transfer the integer tiling.
-/

noncomputable section
namespace Poly.HexPlane
open Set Hepta HexGrid

/-- Real version of `HexGrid.lin` in axial coordinates. -/
def perm (c : Fin 12) (p : ℝ × ℝ) : ℝ × ℝ :=
  let x := p.1
  let y := p.2
  let z := -x - y
  ![(x,y), (-x,-y), (x,z), (-x,-z), (y,x), (-y,-x),
    (y,z), (-y,-z), (z,x), (-z,-x), (z,y), (-z,-y)] c

private def invCode : Fin 12 → Fin 12 := ![0,1,2,3,4,5,8,9,6,7,10,11]

theorem perm_surjective (c : Fin 12) : Function.Surjective (perm c) := by
  rintro ⟨x,y⟩
  refine ⟨perm (invCode c) (x,y),?_⟩
  fin_cases c <;> simp [perm, invCode]
  ring

theorem perm_isometry (c : Fin 12) :
    Isometry (fun z : ℂ => E (perm c (E.symm z))) := by
  apply Isometry.of_dist_eq
  intro z w
  obtain ⟨p,rfl⟩ := E.surjective z
  obtain ⟨q,rfl⟩ := E.surjective w
  simp only [E.symm_apply_apply, dist_eq_norm, ← map_sub]
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [E_norm_sq, E_norm_sq]
  fin_cases c <;> simp [perm] <;> ring

/-- The actual linear action on the plane for any of the twelve codes. -/
def signedPerm (c : Fin 12) : Iso :=
  ⟨Equiv.ofBijective _ ⟨(perm_isometry c).injective,
    E.surjective.comp ((perm_surjective c).comp E.symm.surjective)⟩, perm_isometry c⟩

theorem signedPerm_E (c : Fin 12) (p : ℝ × ℝ) :
    signedPerm c (E p) = E (perm c p) := by
  change E (perm c (E.symm (E p))) = _
  rw [E.symm_apply_apply]

private theorem slab_neg {k : ℤ} (hk : k % 3 ≠ 0) (x : ℝ) :
    -x ∈ slab (-k) ↔ x ∈ slab k := by
  have h : -k / 3 = -(k / 3) - 1 := by omega
  rw [slab, h, slab, mem_Icc, mem_Icc]
  push_cast
  constructor <;> intro he <;> constructor <;> linarith

private theorem slab_shift (a k : ℤ) (x : ℝ) :
    x + a ∈ slab (k + 3 * a) ↔ x ∈ slab k := by
  have h : (k + 3*a) / 3 = k / 3 + a := by omega
  rw [slab, h, slab, mem_Icc, mem_Icc]
  push_cast
  constructor <;> intro he <;> constructor <;> linarith

theorem perm_triangle (c : Fin 12) {p : Site} (hp : valid p) :
    signedPerm c '' triangle p = triangle (lin c p) := by
  ext w
  obtain ⟨z,rfl⟩ := (signedPerm c).surjective w
  obtain ⟨⟨x,y⟩,rfl⟩ := E.surjective z
  rw [(signedPerm c).injective.mem_set_image, signedPerm_E]
  rcases p with ⟨a,b⟩
  change a % 3 = b % 3 ∧ a % 3 ≠ 0 at hp
  have hx := slab_neg hp.2 x
  have hy := slab_neg (show b % 3 ≠ 0 by omega) y
  have hz := slab_neg (show (-a-b) % 3 ≠ 0 by omega) (-x-y)
  simp only [neg_sub, sub_neg_eq_add] at hz
  have hz' := hz
  rw [add_comm y x, add_comm b a] at hz'
  fin_cases c <;> simp [triangle, lin, perm, hx, hy, hz, hz', and_comm, and_left_comm, and_assoc]
  · rw [show -y-x = -x-y by ring, show -b-a = -a-b by ring]
    tauto
  · rw [show -y - (-x-y) = x by ring, show -b - (-a-b) = a by ring]
    tauto

/-- The rigid motion encoded by `Pose`. The translation uses unscaled lattice
units, whereas the integer action on centroid labels uses three times these units. -/
def motion (m : Pose) : Iso :=
  (signedPerm m.code).trans (IsometryEquiv.addRight (E (m.a,m.b)))

private theorem translate_triangle (a b : ℤ) (p : Site) :
    (IsometryEquiv.addRight (E ((a:ℝ),(b:ℝ)))) '' triangle p =
      triangle (p.1 + 3*a,p.2 + 3*b) := by
  let f := IsometryEquiv.addRight (E ((a:ℝ),(b:ℝ)))
  ext w
  obtain ⟨z,rfl⟩ := f.surjective w
  change f z ∈ f '' triangle p ↔ _
  rw [f.injective.mem_set_image]
  have ht : -(p.1 + 3*a) - (p.2 + 3*b) = (-p.1-p.2) + 3*(-a-b) := by ring
  have hz := slab_shift (-a-b) (-p.1-p.2) (Z z)
  push_cast at hz
  simp only [triangle, mem_inter_iff, mem_preimage, f, IsometryEquiv.addRight_apply, map_add,
    X_E, Y_E, Z_E, ht, hz, slab_shift]

theorem motion_triangle (m : Pose) {p : Site} (hp : valid p) :
    motion m '' triangle p = triangle (act m p) := by
  change ((IsometryEquiv.addRight (E (m.a,m.b))) ∘ signedPerm m.code) '' triangle p =
      triangle (act m p)
  rw [image_comp, perm_triangle m.code hp, translate_triangle]
  rfl

end Poly.HexPlane
