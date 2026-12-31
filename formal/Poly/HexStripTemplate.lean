module

public import Poly.HexStripAlternating

@[expose] public section

/-! The alternating area contribution of a row, up to its initial
sign, is determined by the prototype. The only trace positions that
matter are the endpoints and the breaks at perpendicular legs. -/

noncomputable section
namespace Poly.HexStrip.Rows

theorem sum_congr_int {ι : Type*} [Fintype ι] {q : ℤ} {f g : ι → ℤ}
    (h : ∀ i, f i ≡ g i [ZMOD q]) : ∑ i, f i ≡ ∑ i, g i [ZMOD q] := by
  rw [Int.modEq_iff_dvd,← Finset.sum_sub_distrib]
  exact Finset.dvd_sum (fun i _ => Int.modEq_iff_dvd.mp (h i))

variable {k m : ℕ} {R : Rows 4 k m} {D : R.PerpData}

theorem telescope_nat (F : ℕ → ℤ) (m : ℕ) :
    ∑ l : Fin m, (F (l.val+1) - F l.val) = F m - F 0 := by
  rw [Fin.sum_univ_eq_sum_range (fun l => F (l+1) - F l) m,Finset.sum_range_sub]

namespace EvenData
variable (E : EvenData D)

def K : ℤ := ∑ l : Fin m, χ (E.distMark 2 l.val) *
    (β (E.around (l.val+1)) - β (E.around l.val))

theorem odd_K : Odd E.K := by
  have he : E.K ≡ β (E.around m) - β (E.around 0) [ZMOD 2] := by
    rw [← telescope_nat (fun t => β (E.around t)) m]
    apply sum_congr_int
    intro l
    rcases χ_cases (E.distMark 2 l.val) with h|h <;> rw [h] <;> unfold Int.ModEq <;> omega
  have hL := Nat.odd_iff.mp E.hL
  have ha := E.toLattice.adj
  rw [Int.odd_iff]
  refine Eq.trans he ?_
  rcases E.mark_ends with hm|hm <;>
    simp only [β,around,distMark,hm,E.toLattice.dist_total,E.toLattice.dist_zero] <;> omega

/-- A potential correcting the alternating sign within an uninterrupted
run of neighboring legs. It vanishes at either end of the run. -/
private def errorTerm (s : Fin k) (t : ℕ) :=
  cross (D.pos s t) (R.axis s) - cross (D.pos s E.mark) (R.axis s) * χ (E.around t)

private theorem error_zero (s : Fin k) (t : ℕ) (ht : t ≤ m)
    (he : ∀ j, adj (R.axis s) j → Even (D.pos s t j)) : E.errorTerm s t = 0 :=
  sub_eq_zero.mpr (E.cross_ratio s t ht he)

private theorem correction (s : Fin k) (l : Fin m) :
    χ (E.distMark 2 l.val) * E.errorTerm s (l.val+1) =
      χ (E.distMark 2 (l.val+1)) * E.errorTerm s (l.val+1) := by
  by_cases h : R.offset l = 2
  · have he := (R.perp_iff s l).mpr h
    have ht : E.errorTerm s (l.val+1) = 0 := by
      apply E.error_zero s _ l.isLt
      intro j hj
      exact (E.even_leg s l (j := j)
        (by rw [he]; exact (show ∀ i j : Dir, adj i j → adj (i+2) j by decide) _ _ hj)).2
    rw [ht,mul_zero,mul_zero]
  · rw [distMark,distMark,E.toLattice.dist_next,ite_eq_right h,add_zero]

theorem template (s : Fin k) :
    ∑ l : Fin m, χ (E.distMark 2 l.val) *
      (cross (D.pos s l.val) (R.axis s) - cross (D.pos s (l.val+1)) (R.axis s)) =
      2 * cross (D.pos s E.mark) (R.axis s) * E.K := by
  let F (t : ℕ) := χ (E.distMark 2 t) * E.errorTerm s t
  have h0 : F 0 = 0 := by
    rw [show F 0 = _ from rfl]
    unfold F
    rw [E.error_zero s 0 (by omega) (fun _ h => (E.even_ends s h).1),mul_zero]
  have hm : F m = 0 := by
    unfold F
    rw [E.error_zero s m le_rfl (fun _ h => (E.even_ends s h).2),mul_zero]
  have ht := telescope_nat F m
  rw [hm,h0,sub_zero] at ht
  rw [K,Finset.mul_sum,← sub_eq_zero,← Finset.sum_sub_distrib]
  refine Eq.trans ?_ ((congrArg Neg.neg ht).trans neg_zero)
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro l _
  unfold F
  rw [← E.correction s l]
  unfold errorTerm χ
  ring

end EvenData
end Poly.HexStrip.Rows
