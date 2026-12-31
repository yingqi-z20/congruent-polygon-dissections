module

public import Poly.HexGridBasic
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Tactic.Ring

@[expose] public section

/-! A closed-form enumeration of the triangular cells of a hexagonal board.
A cell has one coordinate whose sign differs from the other two. Choosing that
coordinate and its sign leaves two positive integers with the same nonzero
residue modulo three. Their two triangular arrays form one square. -/

namespace Poly.HexGrid

/-- Cyclic coordinate permutation `(x,y,z) ↦ (y,z,x)`. -/
def rot (r : Fin 3) (p : Site) : Site :=
  ![p, (p.2, -p.1-p.2), (-p.1-p.2,p.1)] r

/-- The unique coordinate with the opposite sign is the first one. -/
def sector (b : Bool) (u v : ℤ) : Site :=
  if b then (u+v, -v) else (-u-v, u)

def admissible (s : ℕ) (u v : ℤ) : Prop :=
  0 < u ∧ 0 < v ∧ u % 3 = v % 3 ∧ u % 3 ≠ 0 ∧ u + v < 3 * (s : ℤ)

theorem board_sector {s : ℕ} (r : Fin 3) (b : Bool) {u v : ℤ}
    (hu : 0 < u) (hv : 0 < v) (hmod : u % 3 = v % 3) (hne : u % 3 ≠ 0) :
    board s (rot r (sector b u v)) ↔ u + v < 3 * (s : ℤ) := by
  fin_cases r <;> cases b <;> simp [rot, sector, board, valid, abs_lt] <;> omega

theorem board_decomp {s : ℕ} {p : Site} (hp : board s p) :
    ∃ r b u v, admissible s u v ∧ rot r (sector b u v) = p := by
  rcases p with ⟨x,y⟩
  simp only [board, valid, abs_lt] at hp
  have hx : x ≠ 0 := by omega
  have hy : y ≠ 0 := by omega
  have hz : -x-y ≠ 0 := by omega
  rcases lt_or_gt_of_ne hx with hx|hx <;> rcases lt_or_gt_of_ne hy with hy|hy
  · exact ⟨1, true, -y, -x, by unfold admissible; omega, by simp [rot, sector]⟩
  · rcases lt_or_gt_of_ne hz with hz|hz
    · exact ⟨2, true, -x, x+y, by unfold admissible; omega,
        by simp [rot, sector]⟩
    · exact ⟨0, false, y, -x-y, by unfold admissible; omega,
        by simp [rot, sector, Prod.ext_iff]; omega⟩
  · rcases lt_or_gt_of_ne hz with hz|hz
    · exact ⟨0, true, x+y, -y, by unfold admissible; omega,
        by simp [rot, sector]⟩
    · exact ⟨2, false, -x-y, x, by unfold admissible; omega,
        by simp [rot, sector, Prod.ext_iff]; omega⟩
  · exact ⟨1, false, x, y, by unfold admissible; omega,
      by simp [rot, sector]⟩

theorem sector_inj {r r' : Fin 3} {b b' : Bool} {u v u' v' : ℤ}
    (hu : 0 < u) (hv : 0 < v) (hu' : 0 < u') (hv' : 0 < v')
    (h : rot r (sector b u v) = rot r' (sector b' u' v')) :
    r = r' ∧ b = b' ∧ u = u' ∧ v = v' := by
  fin_cases r <;> fin_cases r' <;> cases b <;> cases b' <;>
    simp [rot, sector, Prod.ext_iff] at h ⊢ <;> omega

/-- Fold the upper triangle of an `s × s` square into the residue-two array. -/
def pair (s : ℕ) (i j : Fin s) : Site :=
  if i.val + j.val < s then (3 * (i.val : ℤ) + 1, 3 * (j.val : ℤ) + 1)
  else (3 * ((s : ℤ)-i.val) - 1, 3 * ((s : ℤ)-j.val) - 1)

theorem pair_admissible {s : ℕ} (i j : Fin s) :
    admissible s (pair s i j).1 (pair s i j).2 := by
  unfold pair admissible
  split <;> dsimp <;> omega

theorem pair_inj {s : ℕ} {i j i' j' : Fin s} (h : pair s i j = pair s i' j') :
    i = i' ∧ j = j' := by
  unfold pair at h
  split_ifs at h <;> simp only [Prod.mk.injEq] at h <;> omega

theorem pair_surj {s : ℕ} {u v : ℤ} (h : admissible s u v) :
    ∃ i j : Fin s, pair s i j = (u,v) := by
  unfold admissible at h
  by_cases hm : u % 3 = 1
  · refine ⟨⟨(u / 3).toNat, by omega⟩, ⟨(v / 3).toNat, by omega⟩, ?_⟩
    unfold pair
    dsimp only
    split <;> simp only [Prod.mk.injEq] <;> omega
  · refine ⟨⟨((s : ℤ) - 1 - u / 3).toNat, by omega⟩,
      ⟨((s : ℤ) - 1 - v / 3).toNat, by omega⟩, ?_⟩
    unfold pair
    dsimp only
    split <;> simp only [Prod.mk.injEq] <;> omega

abbrev Chart (s : ℕ) := Fin 3 × Bool × Fin s × Fin s

def chart (s : ℕ) (c : Chart s) : Site :=
  let w := pair s c.2.2.1 c.2.2.2
  rot c.1 (sector c.2.1 w.1 w.2)

theorem chart_board {s : ℕ} (c : Chart s) : board s (chart s c) := by
  obtain ⟨hu,hv,hm,hn,h⟩ := pair_admissible c.2.2.1 c.2.2.2
  exact (board_sector c.1 c.2.1 hu hv hm hn).mpr h

theorem chart_inj (s : ℕ) : Function.Injective (chart s) := by
  rintro ⟨r,b,i,j⟩ ⟨r',b',i',j'⟩ h
  obtain ⟨hu,hv,_⟩ := pair_admissible i j
  obtain ⟨hu',hv',_⟩ := pair_admissible i' j'
  obtain ⟨rfl,rfl,ha,hb⟩ := sector_inj (r := r) (r' := r') (b := b) (b' := b') hu hv hu' hv' h
  obtain ⟨rfl,rfl⟩ := pair_inj (Prod.ext ha hb)
  rfl

theorem chart_surj {s : ℕ} {p : Site} (hp : board s p) : ∃ c, chart s c = p := by
  obtain ⟨r,b,u,v,ha,rfl⟩ := board_decomp hp
  obtain ⟨i,j,hij⟩ := pair_surj ha
  exact ⟨(r,b,i,j), by simp [chart, hij]⟩

/-- Exact board enumeration. -/
noncomputable def chartEquiv (s : ℕ) : Chart s ≃ {p : Site // board s p} :=
  Equiv.ofBijective (fun c => ⟨chart s c, chart_board c⟩)
    ⟨fun _ _ h => chart_inj s (congrArg Subtype.val h), by
      rintro ⟨p,hp⟩
      obtain ⟨c,rfl⟩ := chart_surj hp
      exact ⟨c,rfl⟩⟩

theorem chart_size (s : ℕ) : Fintype.card (Chart s) = 6 * s^2 := by
  simp [Chart]
  ring

end Poly.HexGrid
