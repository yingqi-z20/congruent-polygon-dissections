module

public import Poly.HexStripPerp
public import Poly.HexStripOctagon

@[expose] public section

/-! The remaining divisibility argument for an even number of axes.
The perpendicular pair gives a common divisor of all direction counts.
Coprime side denominators would leave at least two unused axes, which
is incompatible with the positive area of their joint projection. -/

noncomputable section
namespace Poly.HexStrip

variable {n k m : ℕ} [NeZero n]

namespace Rows
variable (R : Rows n k m)

private theorem unused_area {i : Fin n} (hi : R.pop i = 0) (j : Fin n) :
    R.partArea i j = 0 := by
  rw [pop,Finset.card_eq_zero,Finset.filter_eq_empty_iff] at hi
  exact Finset.sum_eq_zero (fun s hs => ite_eq_right (hi hs))

theorem unused_unique {i j : Fin n} (hi : R.pop i = 0) (hj : R.pop j = 0) : i = j := by
  by_contra h
  have e := R.pair_area h
  rw [R.unused_area hi,R.unused_area hj,add_zero] at e
  exact zero_ne_one e

/-- Here p is the denominator of the sweep width, q that of the
perpendicular trace length, both measured in outer side units. -/
structure PerpData where
  r : Fin n
  hr : r ≠ 0
  hs : -r = r
  p : ℕ
  q : ℕ
  hp : 0 < p
  hq : 0 < q
  width : R.w = 1/(p:ℝ)
  trace : R.span r = 1/(q:ℝ)

theorem parameters (he : Even n) : Nonempty R.PerpData := by
  obtain ⟨a,ha⟩ := he
  have hn := R.hn
  let r : Fin n := ⟨a,by omega⟩
  have hr : r ≠ 0 := by
    intro h
    have h' := congrArg Fin.val h
    simp only [r,Fin.val_zero] at h'
    omega
  have hs : -r = r := by
    rw [neg_eq_iff_add_eq_zero]
    apply Fin.ext
    rw [Fin.val_add,Fin.val_zero,show r.val+r.val = n from ha.symm,Nat.mod_self]
  obtain ⟨p,hp,hw⟩ := R.A.integral R.hn R.wpos R.width
  obtain ⟨q,hq,hl⟩ := R.span_integral hr hs
  exact ⟨⟨r,hr,hs,p,q,hp,hq,
    (eq_div_iff (by positivity)).mpr ((mul_comm ..).trans hw.symm),
    (eq_div_iff (by positivity)).mpr ((mul_comm ..).trans hl.symm)⟩⟩

namespace PerpData
variable {R} (D : R.PerpData)

def g := Nat.gcd D.p D.q
def f := (D.p / D.g) * (D.q / D.g)

theorem factor : D.f * D.g^2 = D.p * D.q := by
  unfold f
  rw [pow_two,mul_mul_mul_comm,Nat.div_mul_cancel (show D.g ∣ D.p from Nat.gcd_dvd_left ..),
    Nat.div_mul_cancel (show D.g ∣ D.q from Nat.gcd_dvd_right ..)]

theorem prod : 2*k = n * (D.p * D.q) := by
  have h := R.perp_total D.hr D.hs
  have hp := D.hp
  have hq := D.hq
  rw [D.width,D.trace] at h
  apply Nat.cast_injective (R := ℝ)
  push_cast
  field_simp at h
  linarith

theorem pop_total (i : Fin n) : R.pop i + R.pop (i+D.r) = D.p*D.q :=
  Nat.mul_left_cancel (NeZero.pos n) ((R.perp_pop D.hr D.hs i).trans D.prod)

theorem divides (i : Fin n) : D.f ∣ R.pop i :=
  R.pop_dvd D.hr D.hs D.hp D.hq D.width D.trace i

theorem gcd_lower_bound : 2 ≤ D.g := by
  have hg : 0 < D.g := Nat.gcd_pos_of_pos_left _ D.hp
  by_contra! hl
  have h1 : D.g = 1 := by omega
  have hf : D.f = D.p*D.q := by simpa only [h1,one_pow,mul_one] using D.factor
  have empty (i : Fin n) : R.pop i = 0 ∨ R.pop (i+D.r) = 0 := by
    by_cases hi : R.pop i = 0
    · exact Or.inl hi
    have hv := Nat.le_of_dvd (Nat.pos_of_ne_zero hi) (D.divides i)
    rw [hf] at hv
    have := D.pop_total i
    omega
  obtain ⟨z,hz⟩ : ∃ z, R.pop z = 0 := by
    rcases empty 0 with h|h <;> exact ⟨_,h⟩
  have hsub : Finset.univ ⊆ ({z,z-D.r} : Finset (Fin n)) := by
    intro i _
    rw [Finset.mem_insert,Finset.mem_singleton,eq_sub_iff_add_eq]
    exact (empty i).imp (fun h => R.unused_unique h hz) (fun h => R.unused_unique h hz)
  have hc := (Finset.card_le_card hsub).trans (Finset.card_insert_le ..)
  rw [Finset.card_univ,Fintype.card_fin,Finset.card_singleton] at hc
  have := R.hn
  omega

include D in
theorem twice_dvd (hn : 5 ≤ n) : 2*n ∣ k := by
  apply R.counts.twice_dvd (g := D.g) hn R.hk D.divides
  rw [mul_assoc,D.factor,D.prod]

end PerpData
end Rows

namespace StripDissection
omit [NeZero n] in
theorem even_axes_iff (hn : 5 ≤ n) (he : Even n) (hk : 0 < k) :
    StripDissection (2*n) k ↔ 2*n ∣ k := by
  refine ⟨?_,full_axes (by omega) hk⟩
  rintro ⟨D,⟨S⟩⟩
  let : NeZero n := ⟨by omega⟩
  obtain ⟨A⟩ := (S.rows D (by omega)).parameters he
  exact A.twice_dvd hn

omit [NeZero n] in
theorem classification (hn : 5 ≤ n) (hk : 0 < k) :
    StripDissection (2*n) k ↔ if Even n then 2*n ∣ k else n ∣ k := by
  split
  · exact even_axes_iff hn ‹_› hk
  · exact odd_axes_iff hn (Nat.not_even_iff_odd.mp ‹_›) hk

end StripDissection
end Poly.HexStrip
