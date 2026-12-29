module
public import Hepta.Flanking
public import Hepta.Exclude42

@[expose] public section
noncomputable section
namespace Hepta.Mirror
open Complex Jet
open scoped ComplexConjugate

/-- A normalized layout with the identity and complex conjugation as its first
two placements. All periods below are computed from the three remaining ones. -/
structure Frame where
  L : Layout 7
  P : Fin 3 → Placement
  fit : ∀ i z, (pack P i).atPt z = L.f i z

theorem frame (h : Five 7) : Nonempty Frame := by
  obtain ⟨L,h₀,h₁,_⟩ := h.reflected_large
  obtain ⟨q,_,e,_⟩ := Layout.normalized_pack h₀ h₁
  refine ⟨L,q,?_⟩
  intro i z
  refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun k => ?_) j) i
  · simp [one,Placement.atPt,h₀]
  · rw [show (0:Fin 4).succ = 1 from rfl,pack_one,h₁]
    simp [flip,Placement.atPt]
  rw [pack_more,e]

namespace Frame
variable (F : Frame) {j k : ℕ}

def g := pack F.P
def m := F.L.turnOrder
def u (i : Fin 3) := (F.P i).alignedU
def h := Nat.lcm (orderOf (F.u 0 / F.u 1)) (orderOf (F.u 0 / F.u 2))
def q := orderOf (F.u 0 ^ F.h)

theorem mpos : 0 < F.m := F.L.order_pos
instance : NeZero F.m := ⟨F.mpos.ne'⟩
theorem large : 63 ≤ F.m := F.L.order_large
theorem dvd21 : 21 ∣ F.m := F.L.twenty_one

theorem realizes : F.L.realizes F.g := by
  intro i
  simp only [Placement.image_eq,Layout.part,show (F.g i).atPt = F.L.f i from funext (F.fit i)]

theorem period_iff : F.m ∣ j ↔ ∀ i, F.u i ^ j = 1 := by
  have e (i) : F.u i ^ j = 1 ↔ (F.P i).u ^ j = 1 := by
    cases hr : (F.P i).rev <;> simp [u,Placement.alignedU,hr]
  simp_rw [e]
  constructor
  · rintro ⟨a,rfl⟩ i
    have hp : HasPeriod F.g F.m := (Layout.period_iff F.fit).mp F.L.period_order
    rw [pow_mul]
    suffices hh : (F.P i).u ^ F.m = 1 by rw [hh,one_pow]
    cases hr : (F.P i).rev
    · simpa [g,one] using hp i.succ.succ 0 (by simp [g,one,hr])
    simpa [g,flip] using hp i.succ.succ 1 (by simp [g,flip,hr])
  intro h
  have hp (i) : (F.g i).u ^ j = 1 := by
    refine Fin.cases ?_ (fun a => Fin.cases ?_ (fun b => ?_) a) i
    · simp [g,one]
    · rw [show (0:Fin 4).succ = 1 from rfl];simp [g,flip]
    simp [g,h]
  exact Layout.turn_dvd ((Layout.period_iff F.fit).mpr fun i l _ => (hp i).trans (hp l).symm)

theorem u_pow (i) : F.u i ^ F.m = 1 := F.period_iff.mp dvd_rfl i

theorem period (i) : (F.g i).u^F.m = 1 := by
  have hp : HasPeriod F.g F.m := (Layout.period_iff F.fit).mp F.L.period_order
  cases hr : (F.g i).rev
  · exact (hp i 0 hr).trans (one_pow _)
  exact (hp i 1 hr).trans (one_pow _)

def D : Diagram F.g F.m where
  origin := fun _ => 1
  normalized i := by rw [Gr.normCoeffs,div_one,F.period]

theorem values (i) : F.D.values i = ((F.g i).u:ℂ) := by
  rw [Diagram.values,Diagram.coeff_val,D,div_one]

theorem flat : F.h ∣ j ↔ ∀ i, F.u 0 ^ j = F.u i ^ j := by
  rw [h,Nat.lcm_dvd_iff,orderOf_dvd_iff_pow_eq_one,orderOf_dvd_iff_pow_eq_one,
    div_pow,div_pow,div_eq_one,div_eq_one]
  constructor
  · rintro ⟨h₁,h₂⟩ i
    fin_cases i
    exact rfl
    exact h₁
    exact h₂
  exact fun a => ⟨a 1,a 2⟩

theorem hm : F.h ∣ F.m := F.flat.mpr fun i => by rw [F.u_pow,F.u_pow]
theorem hpos : 0 < F.h := Nat.pos_of_dvd_of_pos F.hm F.mpos

theorem mul : F.m = F.h * F.q := by
  have e (k) : F.m ∣ F.h*k ↔ F.q ∣ k := by
    rw [q,orderOf_dvd_iff_pow_eq_one,← pow_mul,F.period_iff]
    exact ⟨fun h => h 0,fun h i => (F.flat.mp (dvd_mul_right _ _) i).symm.trans h⟩
  apply Nat.dvd_antisymm ((e _).mpr dvd_rfl)
  obtain ⟨a,ha⟩ := F.hm
  have hd := (e a).mp (dvd_of_eq ha)
  rw [ha]
  exact Nat.mul_dvd_mul_left _ hd

theorem qpos : 0 < F.q := Nat.pos_of_dvd_of_pos (F.mul.symm ▸ dvd_mul_left F.q F.h : F.q ∣ F.m) F.mpos

end Frame
end Hepta.Mirror

