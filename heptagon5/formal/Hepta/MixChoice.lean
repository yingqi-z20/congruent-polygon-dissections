module
public import Hepta.MixTwice

@[expose] public section
noncomputable section
namespace Hepta.Mirror.Hub
open Complex Jet
open scoped ComplexConjugate

open Gr Finset
variable (M : Hub) {j k : ℕ}

open Petal
open scoped Classical
variable {p : ℂ} (w : Germ M.L p) (g : Iso)

open Gap

open Mix Q42
open Filter hiding pi
open Real (pi)

variable {x y : ℝ}


def trackMark (j : ℕ) : Circle :=
  if j=0 then M.a^2 else if j=1 then M.b^2 else if j=2 then M.a else if j=3 then M.b else M.bend

def negativeMark (j : ℕ) := decide (j=0 ∨ j=1 ∨ j=4)

def demands (k j : ℕ) : Prop :=
  (k=0 ∧ (j=0 ∨ j=1)) ∨ (k=1 ∧ (j=0 ∨ j=3)) ∨ (k=2 ∧ (j=2 ∨ j=1)) ∨ (k=3 ∧ j=4)

instance (k j : ℕ) : Decidable (demands k j) := by unfold demands;infer_instance

theorem mark_cases (hr : M.rev=true) (h₀ : M.q w g 1 false=1) :
    ∃ k : ℕ, k≤3 ∧ ∀ j, demands k j → M.q w g (M.trackMark j) (negativeMark j)=1 := by
  by_cases he : M.q w g M.bend true=1
  · refine ⟨3,by decide,?_⟩
    intro j hj
    have hh : j=4 := by unfold demands at hj;omega
    subst j
    exact he
  obtain ⟨_,ha,hb⟩ := M.forks w g 1 h₀
  rw [one_mul,M.balance,hr,Bool.not_true,← pow_two,← bend] at ha
  rw [one_mul,M.balance,hr,Bool.not_true,mul_comm M.b M.a,← pow_two,← bend] at hb
  have hc := M.occ_bound w g M.bend
  rw [occ,bend,mul_div_cancel_right,mul_div_cancel_left,hr] at hc
  have hh : M.q w g M.a false+M.q w g M.b false≤1 := by omega
  have hw : (M.q w g (M.a^2) true=1 ∧ M.q w g (M.b^2) true=1) ∨
      (M.q w g (M.a^2) true=1 ∧ M.q w g M.b false=1) ∨
      (M.q w g M.a false=1 ∧ M.q w g (M.b^2) true=1) := by omega
  rcases hw with ⟨h₁,h₂⟩|⟨h₁,h₂⟩|⟨h₁,h₂⟩
  · refine ⟨0,by decide,?_⟩
    intro j hj
    simp [demands] at hj
    rcases hj with rfl|rfl
    · exact h₁
    exact h₂
  · refine ⟨1,by decide,?_⟩
    intro j hj
    simp [demands] at hj
    rcases hj with rfl|rfl
    · exact h₁
    exact h₂
  refine ⟨2,by decide,?_⟩
  intro j hj
  simp [demands] at hj
  rcases hj with rfl|rfl
  · exact h₁
  exact h₂

def Endpoint (A : ℂ) (k : ℕ) : Prop :=
  k≤3 ∧ ∃ z∈M.L.P, M.L.f 0 z=A ∧
    ∀ j, demands k j → swapConj (negativeMark j) ((M.trackMark j:ℂ)*z)∈M.L.P

theorem endpoint (hr : M.rev=true) {A : ℂ} (ha : A∈M.L.part 0) : ∃ k, M.Endpoint A k := by
  obtain ⟨z,hz,rfl⟩ := ha
  obtain ⟨p,w,g,rfl,he⟩ := M.point_germ hz
  obtain ⟨k,hk,hd⟩ := M.mark_cases w g hr he
  exact ⟨k,hk,_,hz,rfl,fun j hj => M.carries w g _ _ ((hd j hj).symm ▸ Nat.zero_lt_one)⟩

theorem third_endpoint {A : ℂ} (ha : M.Endpoint A 3) :
    M.reversed M.bend A ∈ Hepta.frame 7 1 := by
  obtain ⟨_,z,hz,rfl,he⟩ := ha
  rw [M.reversed_eq]
  exact M.along 0 (he 4 (by decide))

end Hepta.Mirror.Hub

