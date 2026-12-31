module

public import Poly.BoardsTriAddress
public import Poly.BoardsTurn

@[expose] public section

/-! The motions in the two L-tromino constructions of 4454aa.
One reflection and one translation suffice in addition to the rotations.
The coordinate checks apply to the closed triangles, including their edges. -/

noncomputable section
namespace Poly.TriBoards
open Set Hepta Complex Poly.Boards
open scoped ComplexConjugate

/-- Use rays (1,r) or (1,r⁻¹) according to the representative sector. -/
def point (n : ℕ) (q : Key) (b s : Bool) (p : XY) : ℂ :=
  if b then conj (Mesh.value 9 n q s p) else Mesh.value 9 n q s p

theorem point_eq (n : ℕ) (q : Key) (b s : Bool) (p : XY) :
    point n q b s p = (if b then (root n)⁻¹ else 1) * Mesh.value 9 n q (orient b s) p := by
  cases b
  · simp [point, orient]
  · simp only [point, orient, ↓reduceIte, Mesh.mirror_value, ← mul_assoc,
      inv_mul_cancel₀ (sec_root_ne n), one_mul]

theorem reflected_point (n : ℕ) (q : Key) (b s : Bool) (p : XY) :
    root n * conj (point n q b s p) =
      (if b then root n else 1) * Mesh.value 9 n q (orient b (!s)) p := by
  cases b
  · simp [point, orient, Mesh.mirror_value]
  · simp [point, orient]

/-- The first arm translates X to C, and the other translates the
mirror of Y to the mirror of C. Both adjustments follow the real axis. -/
theorem center_step (n : ℕ) (B : Block) (b s : Bool) (p : XY) :
    point n (B.key 0) b s p = point n (B.key (arm s)) b s p + (B.step s : ℂ) / 9 := by
  have e : Mesh.value 9 n (B.key 0) s p =
      Mesh.value 9 n (B.key (arm s)) s p + (B.step s : ℂ) / 9 := by
    cases s <;> simp [Mesh.value, Mesh.locate, Block.key, Block.step, arm] <;> ring
  have h9 : conj (9 : ℂ) = 9 := map_natCast (starRingEnd ℂ) 9
  cases b <;> simp [point, e, h9]

variable {a d : ℕ}

def protoPoint (a : ℕ) (b : Fin d) (g : GroupId) (s : Bool) (p : XY) : ℂ :=
  ((block g).step s : ℂ) * point (d*(2*a)) ((block g).key (arm s)) (backward b) s p

def fragment (a : ℕ) (f : Fragment d) : Set ℂ :=
  protoPoint a f.1 f.2.1 f.2.2 '' base

theorem shift_point (a : ℕ) (b : Fin d) (g : GroupId) (s : Bool) (p : XY) :
    protoPoint a b g s p + 1/9 =
      ((block g).step s : ℂ) * point (d*(2*a)) ((block g).key 0) (backward b) s p := by
  rw [protoPoint, center_step, mul_add]
  congr 1
  rcases step_sign g s with h | h <;> rw [h] <;> norm_num

theorem signed_power (hn : 3 ≤ d*(2*a)) (g : GroupId) (s : Bool) :
    root (d*(2*a)) ^ half d a g s = ((block g).step s : ℂ) := by
  have h := Mesh.half_power (show 0 < d*(2*a) by omega) (show d*a*2 = d*(2*a) by ring)
  rcases step_sign g s with he | he <;> simp [half, he, h]

theorem sector_power (hn : 3 ≤ d*(2*a)) (m : Move a) (b : Fin d) (g : GroupId) (s : Bool) :
    root (d*(2*a)) ^ (sector hn m b g s).val =
      root (d*(2*a)) ^ (d*m.2.val) *
        (((block g).step s : ℂ) * root (d*(2*a)) ^ offset (d*(2*a)) (backward b) m.1) := by
  simp only [sector, Mesh.power_mod (show 0 < d*(2*a) by omega), pow_add, signed_power hn]

private theorem offset_direct {n : ℕ} (hn : 3 ≤ n) (b : Bool) (c : Mode) (hc : c ≠ 1) :
    root n ^ offset n b c = if b then (root n)⁻¹ else 1 := by
  cases b <;> simp [offset, hc, Mesh.previous_power (show 0 < n by omega)]

private theorem offset_reflected (n : ℕ) (b : Bool) :
    root n ^ offset n b 1 = if b then root n else 1 := by
  cases b <;> simp [offset]

/-- Apply one operation to the whole piece, and follow it by a rotation. -/
def motion (d : ℕ) (m : Move a) : Iso :=
  let op := if m.1 = 0 then IsometryEquiv.refl ℂ
            else if m.1 = 1 then conjLIE.toIsometryEquiv.trans (rotate (d*(2*a)) 1)
            else IsometryEquiv.addRight (1/9 : ℂ)
  op.trans (rotate (d*(2*a)) (d*m.2.val))

theorem motion_point (hn : 3 ≤ d*(2*a)) (m : Move a) (b : Fin d) (g : GroupId)
    (s : Bool) (p : XY) :
    motion d m (protoPoint a b g s p) =
      root (d*(2*a)) ^ (sector hn m b g s).val *
        Mesh.value 9 (d*(2*a)) ((block g).key (slot (backward b) m.1 s).1)
          (slot (backward b) m.1 s).2 p := by
  rw [sector_power]
  let n := d*(2*a)
  rcases m with ⟨c, i⟩
  fin_cases c
  · change root n ^ (d*i.val) * protoPoint a b g s p =
      root n ^ (d*i.val) * (((block g).step s : ℂ) * root n ^ offset n (backward b) 0) *
        Mesh.value 9 n ((block g).key (arm s)) (orient (backward b) s) p
    rw [protoPoint, point_eq, offset_direct hn _ 0 (by decide)]
    dsimp [n]
    ring
  · change root n ^ (d*i.val) * (root n ^ 1 * conj (protoPoint a b g s p)) =
      root n ^ (d*i.val) * (((block g).step s : ℂ) * root n ^ offset n (backward b) 1) *
        Mesh.value 9 n ((block g).key (arm s)) (orient (backward b) (!s)) p
    rw [protoPoint, pow_one, map_mul, map_intCast, mul_left_comm (root n),
      reflected_point, offset_reflected]
    dsimp [n]
    ring
  · change root n ^ (d*i.val) * (protoPoint a b g s p + 1/9) =
      root n ^ (d*i.val) * (((block g).step s : ℂ) * root n ^ offset n (backward b) 2) *
        Mesh.value 9 n ((block g).key 0) (orient (backward b) s) p
    rw [shift_point, point_eq, offset_direct hn _ 2 (by decide)]
    dsimp [n]
    ring

def atom {n : ℕ} (hn : 3 ≤ n) (i : Fin n) (g : Label) : Set ℂ :=
  Mesh.tile 9 hn i ((block g.1).key g.2.1) g.2.2

theorem motion_fragment (hn : 3 ≤ d*(2*a)) (m : Move a) (f : Fragment d) :
    motion d m '' fragment a f =
      atom hn (address hn (m, f)).1 (address hn (m, f)).2 := by
  rcases f with ⟨b,g,s⟩
  rw [fragment, image_image]
  change _ = Mesh.place 9 hn (sector hn m b g s)
    ((block g).key (slot (backward b) m.1 s).1) (slot (backward b) m.1 s).2 '' base
  apply image_congr
  intro p _
  rw [Mesh.place_value]
  exact motion_point hn m b g s p

end Poly.TriBoards
