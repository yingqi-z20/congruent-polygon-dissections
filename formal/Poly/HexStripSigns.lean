module

public import Poly.HexStripOddWidth

@[expose] public section

/-! Integer-valued signs along the lifted trace. -/
noncomputable section
namespace Poly.HexStrip.Rows
open Hepta Set HexArrows
variable {k m : ℕ} (R : Rows 4 k m)

abbrev Vec := Dir → ℤ

def adj (i j : Dir) := i.val % 2 ≠ j.val % 2
instance (i j : Dir) : Decidable (adj i j) := by unfold adj; infer_instance

theorem adj_symm {i j : Dir} (h : adj i j) : adj j i := Ne.symm h

theorem adj_ne {i j : Dir} (h : adj i j) : i ≠ j := by
  rintro rfl; exact h rfl

theorem adjacent_iff (i j : Dir) : adj i j ↔ j-i = 1 ∨ j-i = 3 :=
  (show ∀ i j : Dir, adj i j ↔ j-i = 1 ∨ j-i = 3 by decide) i j

theorem leg_case (s : Fin k) (l : Fin m) :
    adj (R.axis s) (R.A.V (s,l)) ∨ R.A.V (s,l) = R.axis s + 2 :=
  (show ∀ i j : Dir, i ≠ j → adj i j ∨ j = i+2 by decide) _ _ (R.leg_ne s l)

def turnSign (i j : Dir) : ℤ := if i < j then 1 else -1
def eps (x : ℝ) : ℤ := if 0 < x then 1 else -1

theorem eps_cast (x : ℝ) : (eps x : ℝ) = polarity x := by
  unfold eps polarity; split <;> simp

theorem eps_cases (x : ℝ) : eps x = 1 ∨ eps x = -1 := by unfold eps; split <;> simp

theorem eps_mul_abs (x : ℝ) : (eps x:ℝ)*|x| = x := by
  rw [eps_cast,polarity]
  split
  · rename_i h; rw [abs_of_pos h,one_mul]
  · rename_i h; rw [abs_of_nonpos (le_of_not_gt h),neg_one_mul,neg_neg]

theorem turnSign_cast {i j : Dir} (h : i ≠ j) : (turnSign i j : ℝ) = σ i j := by
  unfold turnSign σ polarity
  rcases lt_or_gt_of_ne h with h|h
  · rw [ite_eq_left h,ite_eq_left (edge_height_pos (by decide) h),Int.cast_one]
  · rw [ite_eq_right h.not_gt,ite_eq_right (edge_height_neg (by decide) h).not_gt]
    simp

def orient (s : Fin k) : ℤ := eps (R.A.a (s,R.first))
def sense (s : Fin k) : ℤ := eps (height (R.sweep s) (R.T.v (s,R.first))) * R.orient s

theorem orient_cases (s : Fin k) : R.orient s = 1 ∨ R.orient s = -1 := eps_cases _

theorem sense_cases (s : Fin k) : R.sense s = 1 ∨ R.sense s = -1 := by
  unfold sense
  rcases R.orient_cases s with h|h <;> rw [h] <;>
    rcases eps_cases (height (R.sweep s) (R.T.v (s,R.first))) with h|h <;> simp [h]

theorem face_sign (s : Fin k) (l : Fin m) :
    eps (height (R.T.u (s,l)) (R.T.v (s,l))) = R.sense s * R.orient s := by
  apply Int.cast_injective (α := ℝ)
  simp only [sense,orient,sweep,Int.cast_mul,eps_cast,mul_assoc,polarity_sq,mul_one]
  exact R.same_polarity s l

theorem sweep_length (s : Fin k) (l : Fin m) :
    R.A.a (s,l) = (R.orient s:ℝ) * R.w := by
  rw [orient,(R.A.equal_u R.hn (R.same s l R.first)).2,← R.width (s,R.first),eps_mul_abs]

theorem trace_length (s : Fin k) (l : Fin m) :
    R.A.b (s,l) =
      ((R.sense s * turnSign (R.axis s) (R.A.V (s,l)) : ℤ) : ℝ) * R.L l := by
  have h : (R.sense s:ℝ) =
      σ (R.axis s) (R.A.V (s,l)) * polarity (R.A.b (s,l)) := by
    rw [sense,orient,sweep,Int.cast_mul,eps_cast,eps_cast,← R.same_polarity s l,
      R.A.u_eq,R.A.v_eq,polarity_height R.hn (R.A.distinct _) (R.A.ha _) (R.A.hb _),
      R.hu,(R.A.equal_u R.hn (R.same s l R.first)).2,mul_right_comm,
      mul_assoc _ (polarity (R.A.a (s,R.first))) (polarity (R.A.a (s,R.first))),polarity_sq,mul_one]
    rfl
  rw [Int.cast_mul,turnSign_cast (R.leg_ne s l),h,mul_right_comm _ (polarity _),
    σ,polarity_sq,one_mul,← eps_cast,← show |R.A.b (s,l)| = R.L l from R.length _,eps_mul_abs]

end Poly.HexStrip.Rows
