module

public import Poly.DiameterWeights

@[expose] public section

/-! A group of translations stable under s-th roots of unity.
No discreteness, algebraicity or finite generation is required. -/

noncomputable section
namespace Poly.Area
open Set Diam

structure Shifts (s : ℕ) where
  P : AddSubgroup ℂ
  rotate : ∀ {u x : ℂ}, u^s = 1 → x ∈ P → u*x ∈ P

namespace Shifts
variable {s : ℕ} (L : Shifts s) {u v x y z t : ℂ}

/-- The exceptional cosets and the zero coset. -/
def special (z : ℂ) : Prop :=
  z ∈ L.P ∨ ∃ u : ℂ, u^s = 1 ∧ u ≠ 1 ∧ (u-1)*z ∈ L.P

/-- The additive span of the allowed determinants. The second argument
can equivalently be allowed to range over the additive span of the
special cosets, by bilinearity. -/
def values : AddSubgroup ℂ :=
  AddSubgroup.closure {w | ∃ x ∈ L.P, ∃ y, L.special y ∧ wedge x y = w}

theorem wedge_mem (hx : x ∈ L.P) (hy : L.special y) : wedge x y ∈ L.values :=
  AddSubgroup.subset_closure ⟨x,hx,y,hy,rfl⟩

theorem unit_ne (hs : 0 < s) (hu : u^s = 1) : u ≠ 0 := by
  rintro rfl
  rw [zero_pow hs.ne'] at hu
  exact zero_ne_one hu

theorem inv_unit (hu : u^s = 1) : (u⁻¹)^s = 1 := by rw [inv_pow,hu,inv_one]

theorem mul_unit (hu : u^s = 1) (hv : v^s = 1) : (u*v)^s = 1 := by rw [mul_pow,hu,hv,mul_one]

theorem special_turn (hu : u^s = 1) (hx : L.special x) : L.special (u*x) := by
  rcases hx with hx | ⟨v,hv,he,hy⟩
  · exact .inl (L.rotate hu hx)
  · exact .inr ⟨v,hv,he,by rw [mul_left_comm]; exact L.rotate hu hy⟩

theorem special_iff (hs : 0 < s) (hu : u^s = 1) : L.special (u*x) ↔ L.special x := by
  refine ⟨fun h => ?_, L.special_turn hu⟩
  simpa only [inv_mul_cancel_left₀ (unit_ne hs hu)] using L.special_turn (inv_unit hu) h

open Classical in
def select (S : Set ℂ) : ℂ :=
  if 0 ∈ S then 0 else if h : S.Nonempty then h.choose else 0

theorem select_mem {S : Set ℂ} (h : S.Nonempty) : select S ∈ S := by
  unfold select
  split
  · assumption
  · exact h.choose_spec

theorem select_zero {S : Set ℂ} (h : 0 ∈ S) : select S = 0 := by
  unfold select
  rw [ite_eq_left h]

def orbit (z : ℂ) : Set ℂ := {y | ∃ u : ℂ, u^s = 1 ∧ u*z-y ∈ L.P}

private theorem orbit_ne (z : ℂ) : (L.orbit z).Nonempty :=
  ⟨z,1,one_pow _,by rw [one_mul,sub_self]; exact L.P.zero_mem⟩

private theorem shift_iff (hu : u^s = 1) (ht : t ∈ L.P) :
    u*(z+t)-y ∈ L.P ↔ u*z-y ∈ L.P := by
  rw [show u*(z+t)-y = (u*z-y)+u*t by ring]
  exact ⟨fun h => by simpa using L.P.sub_mem h (L.rotate hu ht),
    fun h => L.P.add_mem h (L.rotate hu ht)⟩

private theorem shift_orbit (z : ℂ) (ht : t ∈ L.P) : L.orbit (z+t) = L.orbit z := by
  ext y
  exact exists_congr fun _ => and_congr_right fun hu => L.shift_iff hu ht

private theorem rotate_orbit (hs : 0 < s) (hu : u^s = 1) (z : ℂ) :
    L.orbit (u*z) = L.orbit z := by
  ext y
  constructor
  · rintro ⟨v,hv,h⟩
    exact ⟨v*u,mul_unit hv hu,by rwa [mul_assoc]⟩
  · rintro ⟨v,hv,h⟩
    exact ⟨v*u⁻¹,mul_unit hv (inv_unit hu),
      by rwa [mul_assoc, inv_mul_cancel_left₀ (unit_ne hs hu)]⟩

def spins (z : ℂ) : Set ℂ := {u | u^s = 1 ∧ u*z - select (L.orbit z) ∈ L.P}

private theorem spin_mem (z : ℂ) : select (L.spins z) ∈ L.spins z :=
  select_mem (select_mem (L.orbit_ne z) : select (L.orbit z) ∈ L.orbit z)

private theorem spin_unique (hs : 0 < s) (hz : ¬ L.special z)
    (hu : u ∈ L.spins z) (hv : v ∈ L.spins z) : u = v := by
  by_contra hne
  have h₀ := unit_ne hs hu.1
  apply hz
  refine .inr ⟨u⁻¹*v,mul_unit (inv_unit hu.1) hv.1,?_,?_⟩
  · intro he
    have := congrArg (u * ·) he
    rw [mul_inv_cancel_left₀ h₀,mul_one] at this
    exact hne this.symm
  · have hi := L.rotate (inv_unit hu.1) (L.P.sub_mem hv.2 hu.2)
    rw [sub_sub_sub_cancel_right, mul_sub, inv_mul_cancel_left₀ h₀] at hi
    rw [sub_mul,one_mul,mul_assoc]
    exact hi

/-- Representatives chosen equivariantly outside the special cosets. -/
def rep (z : ℂ) := (select (L.spins z))⁻¹ * select (L.orbit z)

theorem diff_rep (hs : 0 < s) (z : ℂ) : z - L.rep z ∈ L.P := by
  have hm := L.spin_mem z
  have hi := L.rotate (inv_unit hm.1) hm.2
  rwa [mul_sub, inv_mul_cancel_left₀ (unit_ne hs hm.1)] at hi

theorem rep_shift (z : ℂ) (ht : t ∈ L.P) : L.rep (z+t) = L.rep z := by
  have he : L.spins (z+t) = L.spins z := by
    unfold spins
    rw [L.shift_orbit z ht]
    ext u
    exact and_congr_right fun hu => L.shift_iff hu ht
  rw [rep, rep, he, L.shift_orbit z ht]

theorem rep_mem (hz : z ∈ L.P) : L.rep z = 0 := by
  have h : (0 : ℂ) ∈ L.orbit 0 :=
    ⟨1,one_pow _,by rw [mul_zero,sub_zero]; exact L.P.zero_mem⟩
  have he := L.rep_shift 0 hz
  rw [zero_add,rep,rep,select_zero h,mul_zero] at he
  exact he

theorem rep_turn (hs : 0 < s) (hu : u^s = 1) (hz : ¬ L.special z) :
    L.rep (u*z) = u*L.rep z := by
  have hm := L.spin_mem (u*z)
  have hv : select (L.spins (u*z))*u ∈ L.spins z := by
    refine ⟨mul_unit hm.1 hu, ?_⟩
    rw [mul_assoc, ← L.rotate_orbit hs hu z]
    exact hm.2
  have he := L.spin_unique hs hz hv (L.spin_mem z)
  rw [rep,rep,L.rotate_orbit hs hu z, ← he,mul_inv_rev,← mul_assoc,
    mul_inv_cancel_left₀ (unit_ne hs hu)]

end Shifts
end Poly.Area
