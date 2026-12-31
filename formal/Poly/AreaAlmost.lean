module

public import Poly.AreaVertices
public import Poly.AreaSignedRatio

@[expose] public section

/-! Transfer rotation invariance and translation differences from
equalities almost everywhere to pointwise directional endpoint data. -/

noncomputable section
namespace Poly.Area
open Set Hepta Complex Function MeasureTheory Filter Diam

variable {ι κ : Type*} [Fintype ι] [Fintype κ] {s : ℕ} {u : Circle} {P : AddSubgroup ℂ}

/-- Stability under a single primitive rotation suffices. -/
def shiftsOf (P : AddSubgroup ℂ) (hs : 0 < s) (hu : IsPrimitiveRoot (u:ℂ) s)
    (hP : ∀ x ∈ P, (u:ℂ)*x ∈ P) : Shifts s where
  P := P
  rotate := by
    let : NeZero s := ⟨hs.ne'⟩
    intro v x hv hx
    obtain ⟨j,hj,rfl⟩ := hu.eq_pow_of_pow_eq_one hv
    clear hj hv
    induction j with
    | zero => simpa using hx
    | succ j ih =>
      rw [pow_succ',mul_assoc]
      exact hP _ ih

namespace Chain
variable (X : Chain ι) (Y : Chain κ)

def rotated (u : Circle) : Chain ι where
  part i := turn u (X.part i)
  weight := X.weight
  region i := (X.region i).turned u

theorem rotated_density (u : Circle) (x : ℂ) :
    (X.rotated u⁻¹).density x = X.density ((u:ℂ)*x) := by
  apply Finset.sum_congr rfl
  intro i _
  have he : x ∈ turn u⁻¹ (X.part i) ↔ (u:ℂ)*x ∈ X.part i := by
    constructor
    · rintro ⟨z,hz,rfl⟩
      rwa [Circle.coe_inv,mul_inv_cancel_left₀ (Circle.coe_ne_zero u)]
    · intro hx
      exact ⟨_,hx,by dsimp; exact inv_mul_cancel_left₀ (Circle.coe_ne_zero u) x⟩
  change X.weight i • bit (x ∈ turn u⁻¹ (X.part i)) = X.weight i • bit ((u:ℂ)*x ∈ X.part i)
  rw [he]

theorem rotated_flow (u : Circle) (d z : ℂ) :
    (X.rotated u⁻¹).flow d z = X.flow ((u:ℂ)*d) (u*z) := by
  simp only [rotated,flow,tip_turn,Circle.coe_inv,div_inv_eq_mul,mul_comm _ (u:ℂ)]

/-- Invariance of the actual indicator chain, ignoring null sets. -/
def Invariant (u : Circle) : Prop := ∀ᵐ x ∂volume, X.density ((u:ℂ)*x) = X.density x

theorem rotation_of_invariant (hs : 0 < s) (hu : IsPrimitiveRoot (u:ℂ) s)
    (h : X.Invariant u) : X.RotationInvariant s := by
  let : NeZero s := ⟨hs.ne'⟩
  have he : (X.rotated u⁻¹).density =ᵐ[volume] X.density := by
    filter_upwards [h] with x hx
    rw [X.rotated_density,hx]
  intro v hv d hd z
  obtain ⟨j,hjs,hj⟩ := hu.eq_pow_of_pow_eq_one hv
  rw [← hj]
  clear hj hjs
  induction j with
  | zero => simp
  | succ j ih =>
    have hd' := mul_ne_zero (pow_ne_zero j (Circle.coe_ne_zero u)) hd
    rw [pow_succ',mul_assoc,mul_assoc,← X.rotated_flow,
      (X.rotated u⁻¹).flow_eq X he hd',ih]

def scaledBy (m : ℤ) : Chain ι where
  part := X.part
  weight i := m*X.weight i
  region := X.region

theorem scaled_density (m : ℤ) (x : ℂ) :
    (X.scaledBy m).density x = m • X.density x := by
  simp only [scaledBy,density,Finset.smul_sum,mul_smul]

theorem scaled_flow (m : ℤ) (d z : ℂ) :
    (X.scaledBy m).flow d z = m • X.flow d z := by
  simp only [scaledBy,flow,Finset.smul_sum,mul_smul]

/-- Equality of integer indicator chains up to a finite sum of
translation differences. The equality is required only almost everywhere. -/
def Equivalent (P : AddSubgroup ℂ) (m : ℤ) : Prop :=
  ∃ k : ℕ, ∃ Z : Chain (Fin k), ∃ t : Fin k → ℂ, (∀ i, t i ∈ P) ∧
    ∀ᵐ x ∂volume, m • X.density x - Y.density x =
      (Z.translated t).density x - Z.density x

theorem modShifts_of_equivalent (L : Shifts s) {m : ℤ} (h : X.Equivalent Y L.P m) :
    X.ModShifts Y L m := by
  obtain ⟨k,Z,t,ht,he⟩ := h
  refine ⟨k,Z,t,ht,fun d hd z => ?_⟩
  have hx : ((X.scaledBy m).minus Y).density =ᵐ[volume] ((Z.translated t).minus Z).density := by
    filter_upwards [he] with x hx
    rw [minus_density,minus_density,Pi.sub_apply,Pi.sub_apply,scaled_density,hx]
  have h' := flow_eq _ _ hx hd z
  rw [minus_flow,minus_flow,scaled_flow] at h'
  exact sub_eq_iff_eq_add'.mp h'

theorem area_mem_ae (L : Shifts s) (ho : Odd s) (hu : IsPrimitiveRoot (u:ℂ) s)
    (hrot : X.Invariant u) {m : ℤ} (hm : m ≠ 0) (he : X.Equivalent Y L.P m)
    (hy : Y.onShifts L) :
    8*I*(X.area:ℂ)/(2*s:ℂ) ∈ L.values := by
  rw [← X.formula (d := 1) one_ne_zero]
  exact X.area_mem_of_modShifts Y L ho
    (X.symmetric_of_rotation (X.rotation_of_invariant ho.pos hu hrot)) hm
    (X.modShifts_of_equivalent Y L he) hy one_ne_zero

end Chain
end Poly.Area
