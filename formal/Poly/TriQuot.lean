module

public import Poly.TriQuotBase

@[expose] public section

/-! From the directed rewrites of §4.1 of triangle_more/result/证明.md
to the two equalities used in the group proof. The temporary reserve
of rows is removed separately at the level of the profile calculus. -/

namespace Poly.TriQuot
open TriWords TriGroup Function

namespace Rules
variable {m : ℕ} {R : Word → Word → Prop} (H : Rules m R)

theorem word_down (j : ℤ) (r : ℕ) : H.word (desc j r) = down H.letter j r := H.word_prod _

/-- The slant rule gives a cycle of inequalities, hence an equality. -/
theorem slant_eq (j : ℤ) :
    down H.letter j (2*m+1) = down H.letter (j+1) (2*m+1) := by
  have h (i : ℤ) : down H.letter i (2*m+1) ≤ down H.letter (i+1) (2*m+1) := by
    rw [← H.word_down, ← H.word_down]
    exact H.of_flow (.slant i)
  have hs (i : ℤ) (r : ℕ) :
      down H.letter i (2*m+1) ≤ down H.letter (i+r) (2*m+1) := by
    induction r with
    | zero => simp
    | succ r ih =>
      rw [Nat.cast_succ, ← add_assoc]
      exact ih.trans (h _)
  have hb := hs (j+1) (2*m)
  have hper := down_period H.letter_period (2*m+1) j
  dsimp only at hper
  rw [show j + 1 + ((2*m:ℕ):ℤ) = j + ((2*m+1:ℕ):ℤ) by omega,
    hper] at hb
  exact le_antisymm (h j) hb

/-- Multiplication on the left by a_j^m closes the two horizontal-arm
inequalities into a loop through the identity. -/
theorem flat_eq (j : ℤ) :
    H.letter j ^ (m+1) = H.letter (j+m+1) * H.letter (j+1) ^ m := by
  have hf := H.of_flow (.flat j)
  have hb := H.of_flow (.back j)
  rw [H.word_run, H.word_cons, H.word_run] at hf
  rw [H.word_append, H.word_run, H.word_run] at hb
  change H.letter j ^ m * H.letter (j+m+1) ≤ H.letter (j+1) ^ (m+1) at hb
  apply mul_left_cancel (a := H.letter j ^ m)
  refine le_antisymm (H.left _ hf) ?_
  rw [← mul_assoc, ← pow_add, show m+(m+1) = 2*m+1 by omega, H.letter_pow]
  have ho := H.right (H.letter (j+1) ^ m) hb
  rwa [← pow_add, show m+1+m = 2*m+1 by omega, H.letter_pow] at ho

/-- After appending the complementary descending word, the two slanted
bent-piece rules give a loop through the common value of the slope. -/
theorem diag_eq (j : ℤ) :
    down H.letter j m * H.letter (j+m+1) =
      down H.letter (j+1) m * H.letter (j+1) := by
  have hd := H.of_flow (.diag j)
  rw [H.word_down, down_succ, show j-m = j+m+1-((2*m+1:ℕ):ℤ) by omega,
    H.letter_period.sub_eq, H.word_append, H.word_down] at hd
  have ho := H.of_flow (.other (j+1))
  rw [H.word_cons, H.word_down, H.word_append, H.word_down,
    show j+1+m-1 = j+m by omega] at ho
  have hg : Periodic (fun j => down H.letter j (2*m+1)) 1 := fun i => (H.slant_eq i).symm
  obtain ⟨hr, hl⟩ := down_split H.letter_period (fun i => at_zero hg i)
  have h₁ := hl (j+m)
  have hper := down_period H.letter_period m j
  dsimp only at hper
  rw [show j+m+m+1 = j + ((2*m+1:ℕ):ℤ) by omega,
    hper] at h₁
  apply mul_right_cancel (b := down H.letter (j+m) m)
  refine le_antisymm (H.right _ hd) ?_
  rw [h₁, mul_assoc, ← hr (j+1), mul_assoc]
  exact H.left _ ho

theorem slope : H.word (desc 0 (2*m+1)) = 1 := by
  rw [H.word_prod]
  exact slope_one m H.letter H.letter_period H.letter_pow H.flat_eq H.diag_eq H.slant_eq

end Rules

/-- Abstract reachability using the profile rules and temporary insertion
or deletion of a full group of equal rows. -/
theorem empty_slope (m : ℕ) (R : Word → Word → Prop)
    (rflow : ∀ {u v}, Flow m u v → R u v)
    (rtrans : ∀ {u v w}, R u v → R v w → R u w)
    (rapp : ∀ {u v w z}, R u v → R w z → R (u ++ w) (v ++ z))
    (radd : ∀ j, R [] (run j (2*m+1)))
    (rdel : ∀ j, R (run j (2*m+1)) []) :
    R [] (desc 0 (2*m+1)) := by
  let H : Rules m R := ⟨rflow, rtrans, rapp, radd, rdel⟩
  exact (H.word_eq.mp (H.word_nil.trans H.slope.symm)).1

end Poly.TriQuot
