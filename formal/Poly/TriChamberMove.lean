module

public import Poly.TriChamberGrid

@[expose] public section

/-! The 3(2m+1) motions of the odd construction. The prototype keeps
two center chambers per board piece. Three rotations fill the centers,
and all six poses are used after each nonzero translation. -/

noncomputable section
namespace Poly.TriChamber
open Set Hepta Complex Common TriBoard Boards
open scoped ComplexConjugate
local notation "ω" => root 3

variable {N m : ℕ} {G : Type}

def advance (N j : ℕ) : Iso :=
  IsometryEquiv.addRight ((N : ℂ)⁻¹ * ((j : ℂ) * (ω-1)))

theorem advance_point (N j : ℕ) (u : Bool) (c : Point) (b : Bool) (k : Fin 3) (z : ℂ) :
    advance N j (sym 3 (align b k) (place N (packKey u c) z)) =
    sym 3 (align b k) (place N (packKey u (c + j • TriBoard.dir b k)) z) := by
  have hN : conj (N : ℂ)⁻¹ = (N : ℂ)⁻¹ := by simp
  have hj : conj (j : ℂ) = j := by simp
  simp only [advance, IsometryEquiv.addRight_apply, place, weight_step,
    sym_scalar _ hN, sym_add, sym_scalar _ hj, align_dir]
  change (N : ℂ)⁻¹ * (sym 3 (align b k) (if u then -z else z) +
    sym 3 (align b k) (weight N (packKey u c))) + _ =
    (N : ℂ)⁻¹ * (sym 3 (align b k) (if u then -z else z) +
      (sym 3 (align b k) (weight N (packKey u c)) + _))
  ring

theorem advance_chamber (N j : ℕ) (u : Bool) (c : Point) (b : Bool) (k : Fin 3) :
    advance N j '' chamber N (packKey u c) (align b k) =
      chamber N (packKey u (c + j • TriBoard.dir b k)) (align b k) := by
  simp only [chamber, image_image, advance_point]

abbrev Move (m : ℕ) := Fin 3 ⊕ (Fin m × Pose)

def steps : Move m → ℕ
  | .inl _ => 0
  | .inr (j, _) => j.val+1

def pose : Move m → Pose
  | .inl i => (false, i)
  | .inr (_, p) => p

def spot : Move m → Bool → Spot m
  | .inl _, _ => none
  | .inr (j, _), b => some (b, j)

def motion (N : ℕ) (r : Move m) : Iso :=
  (advance N (steps r)).trans (sym 3 (pose r))

/-- The chamber at the origin of a specified directed arm. -/
def fragment (N : ℕ) (u : Bool) (p : Piece) (b : Bool) : Set ℂ :=
  chamber N (packKey u p.c) (align b (p.ax b))

theorem fragment_cell (hN : 0 < N) (u : Bool) (p : Piece) (b : Bool) :
    Cell (fragment N u p b) := chamber_cell hN _ _

theorem fragment_triangle (N : ℕ) (u : Bool) (p : Piece) (b : Bool) :
    ∃ x y z : ℂ, fragment N u p b = TriGrid.tri x y z := chamber_triangle N _ _

theorem motion_fragment (N : ℕ) (r : Move m) (u : Bool) (p : Piece) (b : Bool) :
    motion N r '' fragment N u p b =
      chamber N (packKey u (p.loc (spot r b))) (compose (pose r) (align b (p.ax b))) := by
  have he : p.loc (spot r b) = p.c + steps r • TriBoard.dir b (p.ax b) := by
    rcases r with i | ⟨j,t⟩ <;> simp [Piece.loc, spot, steps, Piece.d]
  change (sym 3 (pose r) ∘ advance N (steps r)) '' fragment N u p b = _
  rw [image_comp, fragment, advance_chamber, he]
  simp only [chamber, image_image, sym_compose]

def path (p : Piece) (v : Move m × Bool) : Spot m × Pose :=
  (spot v.1 v.2, compose (pose v.1) (align v.2 (p.ax v.2)))

theorem path_inj (p : Piece) : Function.Injective (path (m := m) p) := by
  rintro ⟨r,b⟩ ⟨r',b'⟩ he
  obtain ⟨hs, hp⟩ := Prod.mk.inj he
  rcases r with i | ⟨j,t⟩ <;> rcases r' with i' | ⟨j',t'⟩
  · have hb : b = b' := congrArg Prod.fst hp
    subst b'
    have hi : i = i' := congrArg Prod.snd (compose_inj hp)
    rw [hi]
  · contradiction
  · contradiction
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hs)
    have ht : t = t' := compose_inj hp
    rw [ht]

end Poly.TriChamber
