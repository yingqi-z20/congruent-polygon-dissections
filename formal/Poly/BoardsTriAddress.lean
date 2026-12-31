module

public import Poly.BoardsTriPack

@[expose] public section

/-! Reindexing the three-cell construction. With stride d = 1 one
representative sector suffices. With d = 2 a second one starts on the
preceding ray. Its sector number is always odd, and the first one's even. -/

namespace Poly.TriBoards

abbrev Mode := Fin 3
abbrev Move (a : ℕ) := Mode × Fin (2*a)
abbrev Fragment (d : ℕ) := Fin d × GroupId × Bool

def arm (s : Bool) : Role := if s then 2 else 1

def orient (b s : Bool) : Bool := if b then !s else s

/-- The motion families are the basic copy, reflection, and translation.
Reflection swaps coordinates, as does reversing the representative sector. -/
def slot (b : Bool) (c : Mode) (s : Bool) : Slot :=
  (if c = 2 then 0 else arm s, orient b (if c = 1 then !s else s))

private theorem slot_inj : ∀ (b : Bool) (c c' : Mode) (s s' : Bool),
    slot b c s = slot b c' s' → c = c' ∧ s = s' := by decide +kernel

variable {d a : ℕ}

def backward (b : Fin d) : Bool := decide (b.val ≠ 0)

def half (d a : ℕ) (g : GroupId) (s : Bool) : ℕ :=
  if (block g).step s = -1 then d*a else 0

def offset (n : ℕ) (b : Bool) (c : Mode) : ℕ :=
  if b then (if c = 1 then 1 else n-1) else 0

def sector (hn : 3 ≤ d*(2*a)) (m : Move a) (b : Fin d) (g : GroupId) (s : Bool) :
    Fin (d*(2*a)) :=
  ⟨(d*m.2.val + (half d a g s + offset (d*(2*a)) (backward b) m.1)) % (d*(2*a)),
    Nat.mod_lt _ (by omega)⟩

def address (hn : 3 ≤ d*(2*a)) (u : Move a × Fragment d) : Fin (d*(2*a)) × Label :=
  (sector hn u.1 u.2.1 u.2.2.1 u.2.2.2, u.2.2.1, slot (backward u.2.1) u.1.1 u.2.2.2)

theorem residue (hd : d = 1 ∨ d = 2) (hn : 3 ≤ d*(2*a)) (m : Move a) (b : Fin d)
    (g : GroupId) (s : Bool) : (sector hn m b g s).val % d = b.val := by
  simp only [sector, Nat.mod_mod_of_dvd _ (dvd_mul_right d (2*a))]
  rcases hd with rfl | rfl
  · omega
  · simp only [half, offset, backward, decide_eq_true_eq]
    split_ifs <;> omega

theorem address_inj (hd : d = 1 ∨ d = 2) (hn : 3 ≤ d*(2*a)) :
    Function.Injective (address hn) := by
  rintro ⟨⟨c,i⟩,b,g,s⟩ ⟨⟨c',i'⟩,b',g',s'⟩ h
  simp only [address, Prod.mk.injEq] at h
  obtain ⟨hs, rfl, ht⟩ := h
  have hb : b = b' := by
    apply Fin.ext
    rw [← residue hd hn (c,i) b g s, hs, residue hd]
  subst b'
  obtain ⟨rfl, rfl⟩ := slot_inj _ _ _ _ _ ht
  have hx := congrArg Fin.val hs
  simp only [sector] at hx
  have hmod : d*i.val ≡ d*i'.val [MOD d*(2*a)] :=
    Nat.ModEq.add_right_cancel
      (Nat.ModEq.refl (half d a g s + offset (d*(2*a)) (backward b) c)) hx
  have hpos : 0 < d := by omega
  have hi := hmod.eq_of_lt_of_lt (Nat.mul_lt_mul_of_pos_left i.isLt hpos)
    (Nat.mul_lt_mul_of_pos_left i'.isLt hpos)
  rw [show i = i' from Fin.ext (Nat.eq_of_mul_eq_mul_left hpos hi)]

theorem move_count (a : ℕ) : Fintype.card (Move a) = 6*a := by
  simp [Move, Mode]
  ring

theorem fragment_count (d : ℕ) : Fintype.card (Fragment d) = 54*d := by
  simp [Fragment, GroupId]
  ring

theorem address_bijective (hd : d = 1 ∨ d = 2) (hn : 3 ≤ d*(2*a)) :
    Function.Bijective (address hn) := by
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨address_inj hd hn, ?_⟩
  rw [Fintype.card_prod, move_count, fragment_count]
  simp [Label, Slot, Role, GroupId]
  ring

end Poly.TriBoards
