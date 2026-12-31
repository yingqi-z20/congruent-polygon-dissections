module

public import Poly.TriGroupPeriod
public import Poly.TriWords

@[expose] public section

/-! The pure group-theoretic conclusion of §§4.2–4.4 of
triangle_more/result/证明.md. No commutativity hypothesis is used. -/

namespace Poly.TriGroup
open Function TriWords
variable {G : Type*} [Group G]

/-- Ordered product of the letters at j, j−1, …, j−r+1. -/
def down (a : ℤ → G) (j : ℤ) (r : ℕ) := ((desc j r).map a).prod

theorem down_zero (a : ℤ → G) (j : ℤ) : down a j 0 = 1 := by simp [down, desc]

theorem down_succ (a : ℤ → G) (j : ℤ) (r : ℕ) :
    down a j (r+1) = down a j r * a (j-r) := by
  simp [down, desc, List.range_succ]

theorem down_add (a : ℤ → G) (j : ℤ) (r s : ℕ) :
    down a j (r+s) = down a j r * down a (j-r) s := by
  induction s with
  | zero => simp [down_zero]
  | succ s ih =>
    rw [← Nat.add_assoc, down_succ, ih, down_succ a (j-r), ← mul_assoc,
      show j - ((r+s:ℕ):ℤ) = j - r - s by omega]

theorem down_period {a : ℤ → G} {q : ℤ} (ha : Periodic a q) (r : ℕ) :
    Periodic (fun j => down a j r) q := by
  intro j
  induction r with
  | zero => simp [down_zero]
  | succ r ih =>
    dsimp only at ih ⊢
    rw [down_succ, down_succ, ih, show j + q - r = j - r + q by omega, ha]

theorem down_split {m : ℕ} {a : ℤ → G} {g : G}
    (ha : Periodic a ((2*m+1 : ℕ) : ℤ))
    (hg : ∀ j, down a j (2*m+1) = g) :
    (∀ j, down a j m * down a (j+m+1) m * a (j+1) = g) ∧
    (∀ j, down a (j+m+1) m * a (j+1) * down a j m = g) := by
  constructor
  · intro j
    have h := hg j
    rw [down_succ, show 2*m = m+m by omega, down_add,
      show j - m = j + m + 1 - ((2*m+1:ℕ):ℤ) by omega,
      show j - ((m+m:ℕ):ℤ) = j+1 - ((2*m+1:ℕ):ℤ) by omega,
      ha.sub_eq] at h
    have hb := (down_period ha m).sub_eq (j+m+1)
    rwa [hb] at h
  · intro j
    have h := hg (j+m+1)
    rwa [show 2*m+1 = m+1+m by omega, down_add, down_succ,
      show j+m+1 - m = j+1 by omega, show j+m+1 - ((m+1:ℕ):ℤ) = j by omega] at h

/-- The descending word of length q is trivial in any group obeying
periodicity, q-torsion of each letter, the two bent-piece identities
(1) and (2), and the equalities of adjacent descending words. -/
theorem slope_one (m : ℕ) (a : ℤ → G)
    (ha : Periodic a ((2*m+1 : ℕ) : ℤ))
    (hp : ∀ j, a j ^ (2*m+1) = 1)
    (hf : ∀ j, a j ^ (m+1) = a (j+m+1) * a (j+1) ^ m)
    (hb : ∀ j, ((desc j m).map a).prod * a (j+m+1) =
      ((desc (j+1) m).map a).prod * a (j+1))
    (hg : ∀ j, ((desc j (2*m+1)).map a).prod = ((desc (j+1) (2*m+1)).map a).prod) :
    ((desc 0 (2*m+1)).map a).prod = 1 := by
  have hg' : Periodic (fun j => down a j (2*m+1)) 1 := fun j => (hg j).symm
  obtain ⟨hr, hl⟩ := down_split ha (fun j => at_zero hg' j)
  obtain ⟨hdq, hd3⟩ := period_three (b := fun j => down a j m) ha hp hf hb hr hl
  have hv0 : v m a 0 ^ (2*m+1) = 1 := by
    rw [v, ← pow_mul, mul_comm (m+1) (2*m+1), pow_mul, hp, one_pow]
  refine ordered_product_one (v_period ha) hv0 hdq hd3 (fun _ => rfl)
    (d_alt ha hp hf) (p := down a 0) (down_zero _ _) ?_
  intro r
  have he : -2*(r:ℤ)*(m+1) = 0-r - r*((2*m+1 : ℕ) : ℤ) := by
    push_cast
    ring
  rw [down_succ, mul_assoc, v, he, ha.sub_nat_mul_eq, square hp]

end Poly.TriGroup
