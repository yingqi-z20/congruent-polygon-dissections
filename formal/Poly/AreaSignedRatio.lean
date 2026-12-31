module

public import Poly.AreaRing

@[expose] public section

/-! Both signs of a rational ratio and the equivalent pointwise
rotation hypothesis for the endpoint version of the chain theorem. -/

noncomputable section
namespace Poly.Area
open Hepta Set Complex Function Diam

variable {R : RingC} {n s M : ℕ}

theorem Shifts.ratCast (L : Shifts s) (ho : Odd s) (hs : root s ∈ R)
    (hc : ConjClosed R) (hM : ∀ z ∈ L.P, (M:ℂ)*z ∈ R)
    (hn : 5 ≤ n) (hne : n ≠ 6) (hr : root n ∈ R) {q : ℚ}
    (h : (q:ℂ)*(root n-(root n)⁻¹) ∈ L.values) : (M:ℂ)^2*q ∈ R := by
  rcases le_total 0 q.num with hpos | hneg
  · have he : (q.num.natAbs:ℂ)/q.den = q := by
      rw [Rat.cast_def,← Int.cast_natCast,Int.natAbs_of_nonneg hpos]
    rw [← he]
    exact L.rational ho hs hc hM hn hne hr q.den_pos (by rwa [he])
  · have he : (q.num.natAbs:ℂ)/q.den = -q := by
      rw [Rat.cast_def,← Int.cast_natCast,Int.ofNat_natAbs_of_nonpos hneg,Int.cast_neg,neg_div]
    have h' := L.rational ho hs hc hM hn hne hr (a := q.num.natAbs) q.den_pos
      (by rw [he,neg_mul]; exact L.values.neg_mem h)
    rw [he,mul_neg] at h'
    simpa only [neg_neg] using R.neg_mem h'

namespace Chain
variable {ι κ : Type*} [Fintype ι] [Fintype κ] (X : Chain ι) (Y : Chain κ)

def RotationInvariant (s : ℕ) : Prop :=
  ∀ u : Circle, (u:ℂ)^s = 1 → ∀ d : ℂ, d ≠ 0 → ∀ z : ℂ,
    X.flow ((u:ℂ)*d) (u*z) = X.flow d z

theorem symmetric_of_rotation (hx : X.RotationInvariant s) : X.Symmetric s := by
  intro u hu d hd w
  let v := (u:ℂ)⁻¹*d
  have hv : v ≠ 0 := mul_ne_zero (inv_ne_zero (Circle.coe_ne_zero u)) hd
  have he : (u:ℂ)*v = d := mul_inv_cancel_left₀ (Circle.coe_ne_zero u) _
  have he' : X.value (fun P => ev d w (turn u P)) =
      X.value (ev v (fun z => w (u*z))) := by
    unfold value
    rw [← he]
    simp only [ev_turn]
  rw [he',X.value_eq_flow hv,X.value_eq_flow hd]
  conv_rhs => rw [← finsum_comp_equiv (rotation u).toEquiv]
  apply finsum_congr
  intro z
  have hr := hx u hu v hv z
  rw [he] at hr
  exact congrArg (· • w (u*z)) hr.symm

theorem ratCast (L : Shifts s) (ho : Odd s) (hs : root s ∈ R) (hc : ConjClosed R)
    (hM : ∀ z ∈ L.P, (M:ℂ)*z ∈ R) (hn : 5 ≤ n) (hne : n ≠ 6) (hr : root n ∈ R)
    {m : ℤ} (hrot : X.RotationInvariant s) (hm : m ≠ 0) (h : X.ModShifts Y L m)
    (hy : Y.onShifts L) {d : ℂ} (hd : d ≠ 0) {q : ℚ}
    (he : X.value (totalArea d) / (2*s:ℂ) = (q:ℂ)*(root n-(root n)⁻¹)) :
    (M:ℂ)^2*q ∈ R := by
  apply L.ratCast ho hs hc hM hn hne hr
  rw [← he]
  exact X.area_mem_of_modShifts Y L ho (X.symmetric_of_rotation hrot) hm h hy hd

end Chain
end Poly.Area
