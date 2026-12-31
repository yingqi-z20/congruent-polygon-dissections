module

public import Poly.AreaDenom
public import Poly.AreaRelation

@[expose] public section

/-! Pass from the additive determinant span to the subring condition.
The scale factor is carried by the translation group, so no change to
the geometry or to the allowed cut positions is necessary. -/

noncomputable section
namespace Poly.Area
open Hepta Set Complex Function Diam
open scoped ComplexConjugate

variable {R : RingC} {s M n a b : ℕ} {x z : ℂ}

def ConjClosed (R : RingC) := ∀ ⦃x : ℂ⦄, x ∈ R → conj x ∈ R

def scaled (M : ℕ) (R : RingC) (ho : Odd s) (hs : root s ∈ R) : Shifts s where
  P := {
    carrier := {x | (M:ℂ)*x ∈ R}
    zero_mem' := by simp
    add_mem' := by
      intro x y hx hy
      simp only [mem_ofPred_eq,mul_add]
      exact R.add_mem hx hy
    neg_mem' := by
      intro x hx
      simp only [mem_ofPred_eq,mul_neg]
      exact R.neg_mem hx }
  rotate := by
    intro u x hu hx
    simp only [AddSubgroup.mem_mk,AddSubmonoid.mem_mk,AddSubsemigroup.mem_mk,mem_ofPred_eq]
    rw [mul_left_comm]
    exact R.mul_mem (root_mem_of_dvd ho.pos hs (dvd_refl _) hu) hx

namespace Shifts
variable (L : Shifts s) (ho : Odd s) (hs : root s ∈ R) (hc : ConjClosed R)
  (hM : ∀ z ∈ L.P, (M:ℂ)*z ∈ R)

include ho hs hc hM in
private theorem special_mul (hz : L.special z) :
    multiplier s * ((M:ℂ)*z) ∈ R ∧ multiplier s * ((M:ℂ)*conj z) ∈ R := by
  rcases hz with hz | ⟨u,hu,he,hz⟩
  · have h := hM _ hz
    exact ⟨R.mul_mem (multiplier_mem ho hs) h, R.mul_mem (multiplier_mem ho hs)
      (by simpa using hc h)⟩
  · have h := hM _ hz
    rw [mul_left_comm] at h
    have hu' : (conj u)^s = 1 := by rw [← map_pow,hu,map_one]
    have he' : conj u ≠ 1 := fun h => he (by simpa using congrArg conj h)
    exact ⟨(multiplier_factor ho hs hu he).apply h,
      (multiplier_factor ho hs hu' he').apply (by simpa using hc h)⟩

include ho hs hc hM in
theorem values_mul (hx : x ∈ L.values) : multiplier s * ((M:ℂ)^2*x) ∈ R := by
  induction hx using AddSubgroup.closure_induction with
  | mem x hx =>
    obtain ⟨a,ha,b,hb,rfl⟩ := hx
    obtain ⟨hb,hb'⟩ := L.special_mul ho hs hc hM hb
    have ha' : (M:ℂ)*conj a ∈ R := by simpa using hc (hM a ha)
    convert R.sub_mem (R.mul_mem ha' hb) (R.mul_mem (hM a ha) hb') using 1
    unfold wedge
    ring
  | zero => simp
  | add x y _ _ hx hy =>
    rw [mul_add,mul_add]
    exact R.add_mem hx hy
  | neg x _ hx =>
    rw [mul_neg,mul_neg]
    exact R.neg_mem hx

include ho hs hc hM in
theorem rational (hn : 5 ≤ n) (hne : n ≠ 6) (hr : root n ∈ R) (hb : 0 < b)
    (hx : (a:ℂ)/b * (root n - (root n)⁻¹) ∈ L.values) :
    (M:ℂ)^2 * ((a:ℂ)/b) ∈ R := by
  have h := L.values_mul ho hs hc hM hx
  rw [show (M:ℂ)^2 * ((a:ℂ)/b) = ((↑(M^2*a):ℂ)/b) by push_cast; ring]
  apply rational_mem hn hne hr ho hs hb
  convert h using 1
  push_cast
  ring

end Shifts

theorem Chain.rational {ι κ : Type*} [Fintype ι] [Fintype κ] (X : Chain ι)
    (Y : Chain κ) (L : Shifts s) (ho : Odd s) (hs : root s ∈ R) (hc : ConjClosed R)
    (hM : ∀ z ∈ L.P, (M:ℂ)*z ∈ R) (hn : 5 ≤ n) (hne : n ≠ 6) (hr : root n ∈ R)
    {m : ℤ} (hrot : X.Symmetric s) (hm : m ≠ 0) (h : X.ModShifts Y L m)
    (hy : Y.onShifts L) {d : ℂ} (hd : d ≠ 0) (hb : 0 < b)
    (he : X.value (totalArea d) / (2*s:ℂ) = (a:ℂ)/b * (root n - (root n)⁻¹)) :
    (M:ℂ)^2 * ((a:ℂ)/b) ∈ R :=
  L.rational ho hs hc hM hn hne hr hb (he ▸ X.area_mem_of_modShifts Y L ho hrot hm h hy hd)

end Poly.Area
