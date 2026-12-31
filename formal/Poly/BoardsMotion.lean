module

public import Poly.BoardsAddress

@[expose] public section

/-! Each of the three motion families acts on the entire prototype.
This file relates the isometries of the complex plane to the verified
permutation of triangular cells. -/

noncomputable section
namespace Poly.Boards
open Set Hepta Complex
open scoped ComplexConjugate

/-- Point in a slot of the first sector. -/
def value (n : ℕ) (B : Block) (t : Slot) (p : XY) : ℂ :=
  Mesh.value 15 n (B.key t.1) t.2 p

theorem place_value {n : ℕ} (hn : 3 ≤ n) (i : Fin n) (B : Block) (t : Slot) (p : XY) :
    Mesh.place 15 hn i (B.key t.1) t.2 p = root n ^ i.val * value n B t p :=
  Mesh.place_value 15 hn i _ _ _

theorem mirror_value (n : ℕ) (B : Block) (t : Slot) (p : XY) :
    value n B (mirror t) p = root n * conj (value n B t p) :=
  Mesh.mirror_value 15 n (B.key t.1) t.2 p

/-- The six signed arrows hold pointwise, even on the edges. -/
theorem center_value (n : ℕ) (B : Block) (j : Arm) (p : XY) :
    value n B (center j) p =
      value n B (source j) p + (B.step j : ℂ) / 15 * (if skew j then root n else 1) := by
  fin_cases j <;>
    simp [value, Mesh.value, Mesh.locate, center, source, Block.key, Block.step, skew] <;> ring

variable {a : ℕ}

theorem signed_power (ha : 0 < a) (g : GroupId) (j : Arm) :
    root (6*a) ^ half a g j = ((block g).step j : ℂ) := by
  have hp := Mesh.half_power (show 0 < 6*a by omega) (show 3*a*2 = 6*a by omega)
  rcases step_sign g j with h | h <;> simp [half, h, hp]

private theorem offset_direct (ha : 0 < a) (c : Mode) (hc : c ≠ 2) (j : Arm) :
    root (6*a) ^ offset a c j = if skew j then (root (6*a))⁻¹ else 1 := by
  unfold offset
  rw [ite_eq_right hc]
  split <;> simp [Mesh.previous_power (show 0 < 6*a by omega)]

private theorem offset_reflected (a : ℕ) (j : Arm) :
    root (6*a) ^ offset a 2 j = root (6*a) * (if skew j then root (6*a) else 1) := by
  unfold offset
  rw [ite_eq_left rfl]
  split <;> simp [sq]

theorem sector_power (ha : 0 < a) (m : Move a) (g : GroupId) (j : Arm) :
    root (6*a) ^ (sector ha m g j).val =
      root (6*a) ^ exponent m *
        (((block g).step j : ℂ) * root (6*a) ^ offset a (mode m) j) := by
  simp only [sector, Mesh.power_mod (show 0 < 6*a by omega), pow_add, signed_power ha]

/-- Signs and inverse rotations are used only in defining this fixed shape. -/
def protoPoint (a : ℕ) (g : GroupId) (j : Arm) (p : XY) : ℂ :=
  ((block g).step j : ℂ) * (if skew j then (root (6*a))⁻¹ else 1) *
    value (6*a) (block g) (source j) p

def fragment (a : ℕ) (f : Fragment) : Set ℂ :=
  protoPoint a f.1 f.2 '' base

theorem shift_point (a : ℕ) (g : GroupId) (j : Arm) (p : XY) :
    protoPoint a g j p + 1/15 =
      ((block g).step j : ℂ) * (if skew j then (root (6*a))⁻¹ else 1) *
        value (6*a) (block g) (center j) p := by
  have hr := sec_root_ne (6*a)
  rw [protoPoint, center_value, mul_add]
  congr 1
  rcases step_sign g j with h | h <;> rw [h] <;> split <;> push_cast <;> field_simp

/-- The motions are independent of the group and arm. -/
def motion : Move a → Iso
  | .inl i => rotate (6*a) i.val
  | .inr (i, false) => (IsometryEquiv.addRight (1/15 : ℂ)).trans (rotate (6*a) (3*i.val))
  | .inr (i, true) => ((IsometryEquiv.addRight (1/15 : ℂ)).trans conjLIE.toIsometryEquiv).trans
      (rotate (6*a) (3*i.val+2))

theorem motion_point (ha : 0 < a) (m : Move a) (g : GroupId) (j : Arm) (p : XY) :
    motion m (protoPoint a g j p) =
      root (6*a) ^ (sector ha m g j).val * value (6*a) (block g) (slot (mode m) j) p := by
  rw [sector_power]
  rcases m with i | ⟨i, _ | _⟩
  · simp only [mode, exponent, motion, rotate_apply, protoPoint, offset_direct ha 0 (by decide),
      slot, ↓reduceIte]
    ring
  · simp only [mode, exponent, motion, IsometryEquiv.trans_apply, IsometryEquiv.addRight_apply,
      rotate_apply, shift_point, offset_direct ha 1 (by decide), slot, one_ne_zero, ↓reduceIte]
    ring
  · change root (6*a) ^ (3*i.val + 2) * conj (protoPoint a g j p + 1/15) =
      root (6*a) ^ (3*i.val) * (((block g).step j : ℂ) * root (6*a) ^ offset a 2 j) *
        value (6*a) (block g) (mirror (center j)) p
    rw [pow_add, shift_point, offset_reflected, mirror_value]
    split <;> simp only [map_mul, map_intCast, map_inv₀, map_one, Mesh.conj_root, inv_inv] <;> ring

theorem sides_ge (ha : 0 < a) : 3 ≤ 6*a := by omega

theorem motion_fragment (ha : 0 < a) (m : Move a) (f : Fragment) :
    motion m '' fragment a f =
      atom (sides_ge ha) (address ha (m, f)).1 (address ha (m, f)).2 := by
  rcases f with ⟨g, j⟩
  rw [fragment, image_image]
  change _ = Mesh.place 15 (sides_ge ha) (sector ha m g j)
    ((block g).key (slot (mode m) j).1) (slot (mode m) j).2 '' base
  apply image_congr
  intro p _
  rw [place_value]
  exact motion_point ha m g j p

/-- The unshifted zero rotation is the identity, so every prototype
fragment is itself a triangle of the verified grid. -/
theorem fragment_atom (ha : 0 < a) (f : Fragment) :
    ∃ (i : Fin (6*a)) (g : Label), fragment a f = atom (sides_ge ha) i g := by
  let m : Move a := .inl ⟨0, by omega⟩
  refine ⟨(address ha (m,f)).1, (address ha (m,f)).2, ?_⟩
  rw [← motion_fragment]
  have h : ⇑(motion m) = id := by funext z; simp [m, motion]
  rw [h, image_id]

theorem fragment_cell (ha : 0 < a) (f : Fragment) : Cell (fragment a f) := by
  obtain ⟨i, g, h⟩ := fragment_atom ha f
  rw [h]
  exact atom_cell _ _ _

theorem fragment_triangle (ha : 0 < a) (f : Fragment) :
    ∃ x y z : ℂ, fragment a f = convexHull ℝ {x,y,z} := by
  obtain ⟨i, g, h⟩ := fragment_atom ha f
  rw [h, atom, Mesh.tile_triangle, image_insert_eq, image_insert_eq, image_singleton]
  exact ⟨_, _, _, rfl⟩

end Poly.Boards
