module

public import Poly.HexPlaneFloor

@[expose] public section

/-! Divisibility of the number of rectangles with a prescribed orientation,
without a common grid assumption. -/

noncomputable section
namespace Poly.HexStrip.RectangleTiling
open HexArrows

variable {p q : ℕ} {ι : Type*} [Fintype ι]

private theorem one_direction (hp : 0 < p) (hq : 0 < q)
    (B : ι → Prop) [DecidablePred B] (w c d : ι → ℝ)
    (hb : ∀ t, B t → w t = 1/(p:ℝ) ∧ d t - c t = 1/(q:ℝ))
    (hn : ∀ t, ¬ B t → w t = 1/(q:ℝ))
    (he : ∑ t, w t * (stair q (d t) - stair q (c t)) = (q:ℝ)) :
    p ∣ q * (Finset.univ.filter B).card := by
  have hp' : (p:ℝ) ≠ 0 := by exact_mod_cast hp.ne'
  have hq' : (q:ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  let z (t : ι) : ℤ := if B t then 0 else ⌊(q:ℝ) * d t⌋ - ⌊(q:ℝ) * c t⌋
  have e (t : ι) : (p:ℝ)*q*(w t * (stair q (d t) - stair q (c t))) =
      (q:ℝ)*(if B t then 1 else 0) + (p:ℝ)*(z t : ℝ) := by
    unfold z
    by_cases h : B t
    · have hi : (q:ℝ)*(d t - c t) = 1 := by rw [(hb t h).2,mul_one_div_cancel hq']
      rw [stair_jump (show OnGrid q (d t - c t) from ⟨1,by rw [hi,Int.cast_one]⟩),hi,
        (hb t h).1,ite_eq_left h,ite_eq_left h]
      push_cast
      field_simp; simp
    · rw [(hn t h),ite_eq_right h,ite_eq_right h,stair,stair,Int.cast_sub]
      field_simp
      ring
  have hd := congrArg (fun x : ℝ => (p:ℝ)*q*x) he
  rw [Finset.mul_sum] at hd
  simp_rw [e] at hd
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,Finset.sum_boole] at hd
  apply Int.natCast_dvd_natCast.mp
  refine ⟨(q:ℤ)*q - ∑ t, z t,?_⟩
  apply Int.cast_injective (α := ℝ)
  push_cast
  linear_combination hd

theorem count_dvd (T : RectangleTiling ι 1) (hp : 0 < p) (hq : 0 < q)
    (B : ι → Prop) [DecidablePred B]
    (hb : ∀ t, B t → T.b t - T.a t = 1/(p:ℝ) ∧ T.d t - T.c t = 1/(q:ℝ))
    (hn : ∀ t, ¬ B t → T.b t - T.a t = 1/(q:ℝ) ∧ T.d t - T.c t = 1/(p:ℝ)) :
    (p / Nat.gcd p q) * (q / Nat.gcd p q) ∣ (Finset.univ.filter B).card := by
  have hd := one_direction hp hq B (fun t => T.b t - T.a t) T.c T.d hb
    (fun t h => (hn t h).1) (by simpa using T.weights one_pos id (stair q))
  have hd' := one_direction hq hp B (fun t => T.d t - T.c t) T.a T.b
    (fun t h => (hb t h).symm) (fun t h => (hn t h).2)
    (by simpa only [stair_one,stair_zero,id_eq,sub_zero,mul_one,mul_comm] using
      T.weights one_pos (stair p) id)
  have hg := Nat.gcd_pos_of_pos_left q hp
  have cop := Nat.coprime_div_gcd_div_gcd hg
  apply cop.mul_dvd_of_dvd_of_dvd
  · apply cop.dvd_of_dvd_mul_left
    apply Nat.dvd_of_mul_dvd_mul_left hg
    rwa [← mul_assoc,Nat.mul_div_cancel' (Nat.gcd_dvd_left p q),
      Nat.mul_div_cancel' (Nat.gcd_dvd_right p q)]
  · apply cop.symm.dvd_of_dvd_mul_left
    apply Nat.dvd_of_mul_dvd_mul_left hg
    rwa [← mul_assoc,Nat.mul_div_cancel' (Nat.gcd_dvd_left p q),
      Nat.mul_div_cancel' (Nat.gcd_dvd_right p q)]

end Poly.HexStrip.RectangleTiling
