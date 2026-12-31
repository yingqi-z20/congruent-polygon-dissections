module

public import Poly.HexStripMark
public import Poly.HexStripCommute

@[expose] public section

/-! The even-width branch is impossible. Any remaining octagon
counterexample would supply an odd-width word with the stated profile,
together with its geometric realization. -/

noncomputable section
namespace Poly.HexStrip
namespace Rows
variable {k m : ℕ} {R : Rows 4 k m} {D : R.PerpData}

private theorem odd_even_mod {a b : ℤ} (ha : Odd a) (hb : Even b) : b*a ≡ b [ZMOD 4] := by
  obtain ⟨s,rfl⟩ := ha
  obtain ⟨t,rfl⟩ := hb
  rw [Int.modEq_iff_dvd]
  exact ⟨-t*s,by ring⟩

private theorem odd_times_sign {a b c : ℤ} (ha : Odd a) (hb : b ≡ 1-2*c [ZMOD 4]) :
    a*b ≡ a-2*c [ZMOD 4] := by
  refine (hb.mul_left a).trans ?_
  rw [mul_sub,mul_one,mul_comm a (2*c)]
  exact (Int.ModEq.refl a).sub (odd_even_mod ha (by rw [two_mul]; exact ⟨c,rfl⟩))

private theorem pack_sign {a b x y : ℤ} (ha : a ≡ 1-2*x [ZMOD 4])
    (hb : b ≡ 1-2*y [ZMOD 4]) : a*b ≡ 1-2*(x+y) [ZMOD 4] := by
  refine (ha.mul hb).trans ?_
  rw [Int.modEq_iff_dvd]
  exact ⟨-x*y,by ring⟩

private theorem χ_mod (u : ℤ) : χ u ≡ 1-2*(u/2) [ZMOD 4] := by
  unfold χ β Int.ModEq
  omega

namespace EvenData
variable (E : EvenData D)

theorem sign_mod (s : Fin k) : E.startingSign s ≡ 1-2*E.markSum s [ZMOD 4] := by
  unfold startingSign cross markSum rest
  refine (pack_sign (pack_sign (χ_mod _) (χ_mod _))
    (pack_sign (χ_mod _) (χ_mod _))).trans ?_
  apply exact_mod
  ring

include E in
theorem color_sum : ∑ s, E.axisColor (R.axis s) ≡ k [ZMOD 4] := by
  have he : (k:ℤ) = ∑ i, (R.pop i:ℤ) := by exact_mod_cast R.sum_pop.symm
  rw [sum_over_axis,he]
  apply sum_congr_int
  intro i
  have h := Nat.even_iff.mp (D.even_pop E.h i)
  exact odd_even_mod (E.odd_color i) (Int.even_iff.mpr (by omega))

include E in
theorem impossible : False := by
  have ht := sum_congr_int (fun s => odd_times_sign (E.odd_color (R.axis s)) (E.sign_mod s))
  simp_rw [← E.row_color] at ht
  rw [D.total_charge,color_outer (D.M_mod E.h),Finset.sum_sub_distrib,← Finset.mul_sum] at ht
  have hm := Int.even_iff.mp E.marked_even
  have hk := R.octagon_four
  have hc := E.color_sum
  unfold Int.ModEq at ht hc
  omega

end EvenData
end Rows

open Rows

theorem StripDissection.octagon_word {k : ℕ} (h : StripDissection 8 k) (hk : ¬ 8 ∣ k) :
    ∃ (m : ℕ) (R : Rows 4 k m) (D : R.PerpData), Nonempty (OddData D) := by
  obtain ⟨m,R,D,⟨B⟩⟩ := h.octagon_lattice
  rcases D.branches hk with ⟨hh,hl⟩|⟨hh,hl⟩
  · exact ⟨m,R,D,⟨B.oddData hk hh hl⟩⟩
  · exact (EvenData.impossible ⟨B,hk,hh,hl⟩).elim

end Poly.HexStrip
