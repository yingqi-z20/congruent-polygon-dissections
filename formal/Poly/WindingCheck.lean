module

public import Poly.WindingBasic

@[expose] public section

/-! Tool-independent certificates of tests on finite intervals. An external
program may propose data and split the computation into short runs. Both the
run values and the fact that they exhaust the whole domain are checked by Lean. -/
namespace Poly.Winding
open Finset

def testRange (f : ℕ → Bool) (lo : ℕ) : ℕ → Bool
  | 0 => true
  | l+1 => testRange f lo l && f (lo+l)

def Checked (f : ℕ → Bool) (a b : ℕ) : Prop := ∀ i : ℕ, a ≤ i → i < b → f i = true

theorem of_test {f : ℕ → Bool} {a b : ℕ} (h : testRange f a (b-a) = true) :
    Checked f a b := by
  suffices ∀ l, testRange f a l = true → Checked f a (a+l) by
    exact fun i hi hj => this (b-a) h i hi (by omega)
  intro l
  induction l with
  | zero => intro _ i hi hj; omega
  | succ l ih =>
    rw [testRange,Bool.and_eq_true]
    rintro ⟨hl,hr⟩ i hi hj
    by_cases he : i = a+l
    · rwa [he]
    · exact ih hl i hi (by omega)

theorem Checked.join {f : ℕ → Bool} {a b c : ℕ} (l : Checked f a b) (r : Checked f b c) :
    Checked f a c := fun i hi hj => (lt_or_ge i b).elim (l i hi) (fun h => r i h hj)

theorem Checked.at_lt {f : ℕ → Bool} {b : ℕ} (h : Checked f 0 b) {i : ℕ} (hi : i < b) :
    f i = true := h i (by omega) hi

theorem sum_grid (f : ℕ → ℤ) (k t : ℕ) :
    ∑ i ∈ range (k*t), f i =
      ∑ g : Fin k, ∑ j : Fin t, f (g.val*t+j.val) := by
  rw [Fin.sum_univ_eq_sum_range (fun i => ∑ j : Fin t, f (i*t+j.val))]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul,sum_range_add,ih,sum_range_succ]
    exact congrArg (_ + ·) (Fin.sum_univ_eq_sum_range (fun j => f (k*t+j)) t).symm

theorem sum_permutation {N : ℕ} {p q : ℕ → ℕ} {f g : ℕ → ℤ}
    (h : ∀ i, i < N → p i < N ∧ q (p i) = i ∧ f i = g (p i)) :
    (∑ i ∈ range N, f i) = ∑ i ∈ range N, g i := by
  let u : Fin N → Fin N := fun i => ⟨p i, (h i i.isLt).1⟩
  have huv : Function.Injective u := by
    intro i j e
    apply Fin.ext
    exact (h i i.isLt).2.1.symm.trans
      ((congrArg q (congrArg Fin.val e)).trans (h j j.isLt).2.1)
  rw [← Fin.sum_univ_eq_sum_range,← Fin.sum_univ_eq_sum_range]
  exact Fintype.sum_equiv (Equiv.ofBijective u (Finite.injective_iff_bijective.mp huv))
    _ _ (fun i => (h i i.isLt).2.2)

end Poly.Winding
