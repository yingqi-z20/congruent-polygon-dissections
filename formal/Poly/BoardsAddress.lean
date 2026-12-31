module

public import Poly.BoardsGrid

@[expose] public section

/-! Reindexing all image triangles, uniformly in the number of sectors.
No search in the parameter `a` is needed. A sector residue modulo three
and one of ten labeled slots recover the motion family and arm. -/

namespace Poly.Boards

abbrev Fragment := GroupId × Arm
abbrev Move (a : ℕ) := Fin (6*a) ⊕ (Fin (2*a) × Bool)
abbrev Mode := Fin 3

/-- Source slots W, X, SY, SW, Y, SX. -/
def source : Arm → Slot
  | 0 => (2, false)
  | 1 => (3, false)
  | 2 => (4, true)
  | 3 => (2, true)
  | 4 => (4, false)
  | _ => (3, true)

/-- Slots p, q, Sp, Sq, p, Sq reached by the unit steps. -/
def center : Arm → Slot
  | 0 => (0, false)
  | 1 => (1, false)
  | 2 => (0, true)
  | 3 => (1, true)
  | 4 => (0, false)
  | _ => (1, true)

def skew (j : Arm) : Bool := decide (4 ≤ j.val)

def mirror (t : Slot) : Slot := (t.1, !t.2)

def slot (c : Mode) (j : Arm) : Slot :=
  if c = 0 then source j else if c = 1 then center j else mirror (center j)

variable {a : ℕ}

def mode : Move a → Mode
  | .inl _ => 0
  | .inr (_, false) => 1
  | .inr (_, true) => 2

def exponent : Move a → ℕ
  | .inl i => i.val
  | .inr (i, _) => 3*i.val

theorem exponent_lt (m : Move a) : exponent m < 6*a := by
  rcases m with i | ⟨i, b⟩ <;> simp only [exponent] <;> omega

private theorem move_eq {m m' : Move a} (h : mode m = mode m') (he : exponent m = exponent m') :
    m = m' := by
  rcases m with i | ⟨i, _ | _⟩ <;> rcases m' with i' | ⟨i', _ | _⟩ <;>
    simp [mode, exponent, Fin.ext_iff] at h he ⊢ <;> omega

/-- Negative signs in the prototype add a half turn to the sector. -/
def half (a : ℕ) (g : GroupId) (j : Arm) : ℕ :=
  if (block g).step j = -1 then 3*a else 0

/-- A skew arm subtracts a sector before reflection. For reflected
motions the basic reflection already advances the sector by one. -/
def offset (a : ℕ) (c : Mode) (j : Arm) : ℕ :=
  if c = 2 then (if skew j then 2 else 1) else (if skew j then 6*a-1 else 0)

def sector (ha : 0 < a) (m : Move a) (g : GroupId) (j : Arm) : Fin (6*a) :=
  ⟨(exponent m + (half a g j + offset a (mode m) j)) % (6*a), Nat.mod_lt _ (by omega)⟩

def address (ha : 0 < a) (u : Move a × Fragment) : Fin (6*a) × Label :=
  (sector ha u.1 u.2.1 u.2.2, u.2.1, slot (mode u.1) u.2.2)

/-- For neighbor slots the residue is irrelevant. For center slots the
residue decides which of the horizontal and skew pieces to use. -/
private def residue (c : Mode) (j : Arm) : ℕ :=
  if c = 0 then 0 else if skew j then 2 else if c = 1 then 0 else 1

private def code (c : Mode) (j : Arm) := (residue c j, slot c j)

private theorem code_inj : ∀ (c c' : Mode) (j j' : Arm),
    code c j = code c' j' → c = c' ∧ j = j' := by decide +kernel

private theorem source_neighbor : ∀ j : Arm, 2 ≤ (source j).1.val := by decide +kernel
private theorem center_inner : ∀ j : Arm, (center j).1.val < 2 := by decide +kernel

private def readCode (i : Fin (6*a)) (t : Slot) : ℕ × Slot :=
  (if 2 ≤ t.1.val then 0 else i.val % 3, t)

private theorem read_sector (ha : 0 < a) (m : Move a) (g : GroupId) (j : Arm) :
    readCode (sector ha m g j) (slot (mode m) j) = code (mode m) j := by
  refine Prod.ext ?_ rfl
  simp only [readCode, code, sector, Nat.mod_mod_of_dvd _ (show 3 ∣ 6*a by omega)]
  rcases m with i | ⟨i, _ | _⟩
  · simp [mode, slot, source_neighbor, residue]
  · simp [mode, slot, residue, exponent, offset, not_le.mpr (center_inner j)]
    unfold half
    split <;> split <;> omega
  · simp [mode, slot, residue, exponent, offset, mirror, not_le.mpr (center_inner j)]
    unfold half
    split <;> split <;> omega

theorem address_inj (ha : 0 < a) : Function.Injective (address ha) := by
  rintro ⟨m,g,j⟩ ⟨m',g',j'⟩ h
  simp only [address, Prod.mk.injEq] at h
  obtain ⟨hs, rfl, ht⟩ := h
  have he := read_sector ha m g j
  rw [hs, ht, read_sector] at he
  obtain ⟨hc, rfl⟩ := code_inj _ _ _ _ he.symm
  have hmod := congrArg Fin.val hs
  simp only [sector, hc] at hmod
  have hx : exponent m ≡ exponent m' [MOD 6*a] :=
    Nat.ModEq.add_right_cancel
      (Nat.ModEq.refl (half a g j + offset a (mode m') j)) hmod
  rw [move_eq hc (hx.eq_of_lt_of_lt (exponent_lt _) (exponent_lt _))]

theorem move_count (a : ℕ) : Fintype.card (Move a) = 10*a := by
  simp [Move]
  omega

theorem fragment_count : Fintype.card Fragment = 270 := by
  simp [Fragment, GroupId, Arm]

/-- For every positive parameter there is exactly one preimage for
each of the `6*a × 450` small triangles. -/
theorem address_bijective (ha : 0 < a) : Function.Bijective (address ha) := by
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨address_inj ha, ?_⟩
  rw [Fintype.card_prod, move_count, fragment_count]
  simp [Label, Slot, Role, GroupId]
  ring

end Poly.Boards
