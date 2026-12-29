module
public import Hepta.FreelyBound

@[expose] public section
noncomputable section
namespace Hepta.Sixth
open Complex
open scoped ComplexConjugate

open Function

def gap (x : Circle) := (x:ℂ)-conj (x:ℂ)

theorem gap_zero (x : Circle) : gap x=0 ↔ x^2=1 := by
  rw [gap,sub_eq_zero,← inv_eq_conj (Circle.norm_coe x),← Circle.coe_inv,Circle.coe_inj,eq_inv_iff_mul_eq_one,sq]

theorem gap_sq {x : Circle} (hx : x^6=1) (hn : gap x≠0) : gap x ^ 2 = -3 := by
  have ha : (x:ℂ)^2≠1 := by
    intro he
    exact hn ((gap_zero x).mpr (Circle.ext (by rw [Circle.coe_pow,he,Circle.coe_one])))
  have hb : (x:ℂ)^6=1 := by rw [← Circle.coe_pow,hx,Circle.coe_one]
  have hc : (x:ℂ)^4+(x:ℂ)^2+1=0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr ha)
    linear_combination hb
  rw [gap,← inv_eq_conj (Circle.norm_coe x)]
  have := Circle.coe_ne_zero x
  field_simp
  linear_combination hc

def sine (a x : Circle) : ℤ := if gap x = 0 then 0 else if gap x = gap a then 1 else -1

theorem proj {a x : Circle} (ha : a^6=1) (hna : gap a≠0) (hx : x^6=1) :
    (sine a x:ℂ)*gap a = gap x := by
  unfold sine
  split
  · simp_all only [Int.cast_zero,zero_mul]
  next hn =>
    split
    · simp_all only [Int.cast_one,one_mul]
    next he =>
      have h := (gap_sq hx hn).trans (gap_sq ha hna).symm
      have ht : gap x = -gap a := (sq_eq_sq_iff_eq_or_eq_neg.mp h).resolve_left he
      simp [ht]

@[simp] theorem sine_one (a : Circle) : sine a 1 = 0 := by simp [sine,gap]
theorem diagonal {a : Circle} (hn : gap a≠0) : sine a a = 1 := by simp [sine,hn]
theorem diagonal_inv {a : Circle} (hn : gap a≠0) : sine a a⁻¹ = -1 := by
  have ht : gap a⁻¹ = -gap a := by
    rw [gap,gap,Circle.coe_inv,inv_eq_conj (Circle.norm_coe a),starRingEnd_self_apply,neg_sub]
  simp [sine,ht,hn,neg_eq_self]

end Hepta.Sixth

