module
public import Hepta.FreeTouch
public import Hepta.RailEnd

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

/-- A lift to the line only needs to agree with the chosen increments along
occupied pairs, not on the entire cyclic group. -/
def Rises (P : Circle → ℝ) (a : Circle) (A : ℝ) :=
  ∀ x : Circle, x^M.h=1 → M.occ w g x=1 → M.occ w g (x*a)=1 →
    P (x*a)=P x+A

def Opened (A B : ℝ) :=
  ∃ P, M.Rises w g P M.a A ∧ M.Rises w g P M.b B

def weightSum (j : ℕ) (b : Bool) (P : Circle → ℝ) :=
  Cycle.fourier (m:=M.h) j (fun x => (P x.val:ℂ)*M.q w g x.val b)

variable {P : Circle → ℝ} {a : Circle} {A : ℝ}

theorem climb (u : M.Rises w g P a A) (ha : a=M.a ∨ a=M.b)
    (x : Circle) (hx : x^M.h=1) (h : M.q w g x false≠0) : P (x*a)=P x+A := by
  obtain ⟨h₀,h₁,h₂⟩ := M.forks w g x (by have := M.q_bound w g x false;omega)
  exact u _ hx h₀ (by rcases ha with rfl|rfl <;> assumption)

theorem fall (u : M.Rises w g P a A) (ha : a=M.a ∨ a=M.b)
    (x : Circle) (hx : x^M.h=1) (h : M.q w g (x*a) true≠0) :
    P x=P (x*a)-A := by
  have h₁ : M.occ w g x=1 := by
    have he := M.balance w g x
    have hl := M.occ_bound w g x
    rcases ha with rfl|rfl <;> omega
  have h₂ : M.occ w g (x*a)=1 := by
    have hb := M.occ_bound w g (x*a)
    cases hr : M.rev
    · rw [M.balance,hr,Bool.not_false] at hb ⊢
      omega
    rw [occ,hr] at hb ⊢
    omega
  rw [u _ hx h₁ h₂,add_sub_cancel_right]

theorem up_sum (u : M.Rises w g P a A) (ha : a=M.a ∨ a=M.b) (hu : a^M.h=1) (j) :
    Cycle.fourier (m:=M.h) j (fun x => (P x.val:ℂ)*M.q w g (x.val/a) false) =
    (a:ℂ)^j * (M.weightSum w g j false P + A*M.slice w g j false) := by
  let f : Cycle M.h → ℂ := fun x => (P x.val:ℂ)*M.q w g (x.val/a) false
  let v : Cycle M.h := ⟨a,hu⟩
  have h : (fun y : Cycle M.h => f (y*v)) =
      (fun y => (P y.val:ℂ)*M.q w g y.val false) +
        (A:ℂ) • (fun y => (M.q w g y.val false:ℂ)) := by
    funext y
    simp only [f,v,Subgroup.coe_mul,mul_div_cancel_right,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    by_cases hh : M.q w g y.val false=0
    · simp [hh]
    rw [M.climb w g u ha _ y.property hh,ofReal_add,add_mul]
  have he := Cycle.shift j f v
  rw [h,map_add,map_smul,smul_eq_mul] at he
  change M.weightSum w g j false P + A*M.slice w g j false = ((a:ℂ)^j)⁻¹ * _ at he
  rw [he,mul_inv_cancel_left₀ (pow_ne_zero _ (Circle.coe_ne_zero _))]

theorem down_sum (u : M.Rises w g P a A) (ha : a=M.a ∨ a=M.b) (hu : a^M.h=1) (j) :
    Cycle.fourier (m:=M.h) j (fun x => (P x.val:ℂ)*M.q w g (x.val*a) true) =
    ((a:ℂ)^j)⁻¹ * (M.weightSum w g j true P - A*M.slice w g j true) := by
  let f : Cycle M.h → ℂ := fun y => (P y.val:ℂ)*M.q w g y.val true
  let v : Cycle M.h := ⟨a,hu⟩
  let r : Cycle M.h → ℂ := fun y => M.q w g y.val true
  have h : (fun x : Cycle M.h => (P x.val:ℂ)*M.q w g (x.val*a) true) =
      (fun y => f (y*v)) - (A:ℂ) • (fun y => r (y*v)) := by
    funext y
    simp only [f,r,v,Subgroup.coe_mul,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    by_cases hh : M.q w g (y.val*a) true=0
    · simp [hh]
    rw [M.fall w g u ha _ y.property hh,ofReal_sub,sub_mul]
  rw [h,map_sub,map_smul,smul_eq_mul,Cycle.shift,Cycle.shift,mul_left_comm (A:ℂ),← mul_sub]
  rfl

end Hepta.Mirror.Hub

