module

public import Poly.HexStripCrossing

@[expose] public section

/-! The parity of the marked-end coordinates. The two possible
crossing corrections have the same parity by the product rule.
Their combined contribution therefore depends only on the sweep
axis, whose multiplicity is even. -/
noncomputable section
namespace Poly.HexStrip.Rows
variable {k m : ℕ} {R : Rows 4 k m} {D : R.PerpData}

theorem sum_over_axis (R : Rows 4 k m) (f : Dir → ℤ) :
    ∑ s, f (R.axis s) = ∑ i, (R.pop i:ℤ) * f i := by
  simp only [pop,← Finset.sum_boole,Finset.sum_mul]
  rw [Finset.sum_comm]
  simp [ite_mul]

def signChange (i : Dir) := η (turnSign i (i+1)) + η (turnSign i (i-1))

theorem eta_sum (s : Fin k) :
    η (R.walkSign s 1) + η (R.walkSign s 3) ≡ signChange (R.axis s) [ZMOD 2] := by
  have hh : ∀ i : Dir, ∀ a b : Dir, ((a = i+1 ∧ b = i-1) ∨ (a = i-1 ∧ b = i+1)) →
      ∀ e : ℤ, (e = 1 ∨ e = -1) →
      η (e * turnSign i a) + η (e * turnSign i b) ≡ signChange i [ZMOD 2] := by
    intro i a b h e he
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rcases he with rfl|rfl <;> fin_cases i <;> decide
  exact hh _ _ _ (R.axisOf_pair s) _ (R.sense_cases s)

namespace EvenData
variable (E : EvenData D)

private theorem product_step (l : Fin m) :
    E.gap 1 3 l.val + E.gap 3 1 l.val =
      changeAt l.val (fun t => E.toLattice.distance 1 t * E.toLattice.distance 3 t) := by
  unfold gap changeAt
  simp only [E.toLattice.dist_next]
  by_cases h : R.offset l = 1
  · rw [ite_eq_left h,ite_eq_right (show R.offset l ≠ 3 by rw [h]; decide)]
    ring
  · rw [ite_eq_right h]; ring

def J (c d : Dir) := ∑ l : Fin m, E.gap c d l.val

theorem pair_gap : E.J 3 1 ≡ E.J 1 3 [ZMOD 2] := by
  have ht : E.J 1 3 + E.J 3 1 =
      (E.toLattice.total 1:ℤ) * E.toLattice.total 3 := by
    rw [J,J,← Finset.sum_add_distrib]
    simp_rw [E.product_step]
    rw [show ∑ l : Fin m, changeAt l.val
        (fun t => E.toLattice.distance 1 t * E.toLattice.distance 3 t) = _ from
      telescope_nat (fun t => E.toLattice.distance 1 t * E.toLattice.distance 3 t) m,
      E.toLattice.dist_total,E.toLattice.dist_total,
      E.toLattice.dist_zero,zero_mul,sub_zero]
  have he := (E.toLattice.even_adj E.h E.hL).1
  have hd : Even (E.J 1 3 + E.J 3 1) := by
    rw [ht]
    apply Even.mul_right
    rw [Nat.even_iff] at he
    rw [Int.even_iff]; omega
  rw [Int.even_iff] at hd
  unfold Int.ModEq; omega

def crossTotal (i : Dir) : ℤ :=
  (∑ l : Fin m, (E.part 1 3 l.val + E.part 3 1 l.val)) + signChange i * E.J 1 3

theorem across (s : Fin k) :
    ∑ l, D.diff s l (halfWeight (R.A.V (s,l))) ≡ E.crossTotal (R.axis s) [ZMOD 2] := by
  refine (sum_congr_int (E.transverse s)).trans ?_
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,crossTotal]
  have h := ((Int.ModEq.refl (η (R.walkSign s 1) * E.J 1 3)).add
    (E.pair_gap.mul_left (η (R.walkSign s 3))))
  rw [← add_mul] at h
  rw [add_assoc]
  exact (h.trans ((eta_sum (R := R) s).mul_right _)).add_left _

theorem marked_row (s : Fin k) :
    ∑ l, D.charge halfWeight s l ≡ E.markSum s +
      (tri ((D.H:ℤ)/2) - E.crossTotal (R.axis s)) [ZMOD 2] := by
  have h : Odd (R.sense s * R.orient s) := by
    rcases R.sense_cases s with hs|hs <;> rcases R.orient_cases s with ho|ho <;>
      rw [hs,ho] <;> norm_num [Int.odd_iff]
  unfold PerpData.charge
  rw [← Finset.mul_sum,Finset.sum_sub_distrib,← add_sub_assoc]
  exact (odd_mod h _).trans ((E.along s).sub (E.across s))

theorem marked_even : Even (∑ s, E.markSum s) := by
  let f (i : Dir) := tri ((D.H:ℤ)/2) - E.crossTotal i
  have ht := sum_congr_int E.marked_row
  rw [D.total_charge,outer_half (D.M_mod E.h),Finset.sum_add_distrib,
    sum_over_axis R f] at ht
  have he : Even (∑ i, (R.pop i:ℤ) * f i) := by
    apply Finset.even_sum
    intro i _
    apply Even.mul_right
    have h := Nat.even_iff.mp (D.even_pop E.h i)
    rw [Int.even_iff]; omega
  rw [Int.even_iff] at he ⊢
  unfold Int.ModEq at ht
  omega

end EvenData
end Poly.HexStrip.Rows
