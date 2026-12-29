module
public import Hepta.HighBands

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

def sep := M.a/M.b

def pile (d : Circle) (b : Bool) :=
  M.q w g d b + M.q w g (d*M.sep) b + M.q w g (d*M.sep*M.sep) b

theorem close (hs : M.sep^3=1) (d : Circle) :
    d*M.sep*M.sep*M.sep=d := by rw [mul_assoc,mul_assoc,← pow_two,← pow_succ',hs,mul_one]

theorem pile_shift (hs : M.sep^3=1) (d : Circle) (b : Bool) :
    M.pile w g (d*M.sep) b=M.pile w g d b := by
  rw [pile,pile,M.close hs]; omega

theorem exclusive (d : Circle) (b : Bool) :
    M.q w g d b + M.q w g (d*M.sep) b ≤ 1 := by
  cases b
  · have h := M.occ_bound w g (d*M.a)
    rw [occ,mul_div_cancel_right,mul_div_assoc,← sep] at h
    omega
  have h := M.occ_bound w g (d/M.b)
  rw [M.balance,div_mul_cancel,div_mul_eq_mul_div,mul_div_assoc,← sep] at h
  omega

theorem pile_le (hs : M.sep^3=1) (d : Circle) (b : Bool) : M.pile w g d b ≤ 1 := by
  have h₀ := M.exclusive w g d b
  have h₁ := M.exclusive w g (d*M.sep) b
  have h₂ := M.exclusive w g (d*M.sep*M.sep) b
  rw [M.close hs] at h₂
  unfold pile
  omega

theorem pile_law (d : Circle) :
    M.pile w g (d/M.a) false + M.pile w g (d/M.b) false + M.pile w g d M.rev =
    M.pile w g (d*M.a) true + M.pile w g (d*M.b) true + M.pile w g d (!M.rev) := by
  have h (x : Circle) := M.balance w g x
  have h₀ := h d
  have h₁ := h (d*M.sep)
  have h₂ := h (d*M.sep*M.sep)
  simp only [occ,pile,mul_comm,mul_left_comm,mul_assoc,div_eq_mul_inv] at h₀ h₁ h₂ ⊢
  omega

theorem pile_match (hs : M.sep^3=1) (d : Circle) :
    M.pile w g d false = M.pile w g d true ∧
    M.pile w g (d/M.a) false = M.pile w g (d*M.a) true := by
  have he := M.pile_law w g d
  have ha : d/M.b=d/M.a*M.sep := by rw [sep,← mul_div_assoc,div_mul_cancel]
  have hb : d*M.a=d*M.b*M.sep := by rw [sep,mul_assoc,mul_div_cancel]
  rw [ha,M.pile_shift w g hs,hb,M.pile_shift w g hs] at he
  have h₀ := M.pile_le w g hs d false
  have h₁ := M.pile_le w g hs d true
  rw [hb,M.pile_shift w g hs]
  cases hr : M.rev <;> simp only [hr,Bool.not_false,Bool.not_true] at he <;> omega

theorem pile_period (hs : M.sep^3=1) (d : Circle) :
    M.pile w g (d*M.a^2) false = M.pile w g d false := by
  have h := (M.pile_match w g hs (d*M.a)).2
  rw [mul_div_cancel_right,mul_assoc,← pow_two,← (M.pile_match w g hs _).1] at h
  exact h.symm

end Hepta.Mirror.Hub

