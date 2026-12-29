module
public import Hepta.TriangleGrid

@[expose] public section
noncomputable section
namespace Hepta.Mirror.Frame
open Complex Jet
open scoped ComplexConjugate

open Gr Finset
variable (F : Frame) {j k : ℕ}

def tile (a : ℕ) := (univ : Finset (Fin F.m)).filter fun j => j.val%F.h = a

theorem tile_card (a) : (F.tile a).card ≤ F.q := by
  apply le_trans _ (by rw [card_range] : (range F.q).card ≤ F.q)
  apply card_le_card_of_injOn (fun j : Fin F.m => j.val/F.h)
  · intro j _
    change j.val/F.h ∈ range F.q
    rw [mem_range,Nat.div_lt_iff_lt_mul F.hpos,mul_comm,← F.mul]
    exact j.isLt
  intro j hj k hk e
  have ht := (mem_filter.mp hj).2.trans (mem_filter.mp hk).2.symm
  apply Fin.ext
  change j.val/F.h=k.val/F.h at e
  exact (Nat.mod_add_div _ F.h).symm.trans (by rw [ht,e,Nat.mod_add_div])

def grid := F.tile F.r ∪ F.tile (F.h-F.r)
def extra := modes F.m 21 ∪ modes F.m 28 ∪ modes F.m 42

theorem grid_iff (j : Fin F.m) : j ∈ F.grid ↔ F.D.agrees j.val := by
  rw [F.agree_grid]
  simp [grid,tile]

theorem grid_size : F.grid.card ≤ 2*F.q :=
  (card_union_le ..).trans (by have := F.tile_card F.r;have := F.tile_card (F.h-F.r);omega)

theorem extra_size : F.extra.card ≤ 36 := by
  unfold extra
  have t (n : ℕ) (h : n=21 ∨ n=28 ∨ n=42) : (modes F.m n).card ≤ 12 :=
    (modes_le F.mpos (show 0<n by omega)).trans (by rcases h with rfl|rfl|rfl <;> decide)
  exact (card_union_le ..).trans (Nat.add_le_add
    ((card_union_le ..).trans (Nat.add_le_add (t _ (by decide)) (t _ (by decide)))) (t _ (by decide)))

theorem bound : nullity (F.D.angular ℂ) ≤ 2*F.q + 36 := by
  apply le_trans _ ((card_union_le ..).trans (Nat.add_le_add F.grid_size F.extra_size))
  apply F.D.upper_simple _ _ F.simple
  intro i hi
  rw [mem_union,F.grid_iff]
  apply or_iff_not_imp_left.mpr
  intro ha
  simpa only [extra,mem_union,mem_modes,or_assoc] using F.rare hi ha

theorem strict (h : ¬7 ∣ F.h) : nullity (F.D.angular ℂ) ≤ 2*F.q := by
  apply le_trans _ F.grid_size
  apply F.D.upper_simple _ _ F.simple
  intro i hi
  exact (F.grid_iff i).mpr (by_contra fun ha => h (F.rare_seven hi ha))

end Hepta.Mirror.Frame

