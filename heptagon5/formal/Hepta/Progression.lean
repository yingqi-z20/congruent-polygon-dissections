module
public import Hepta.WheelVertex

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

open Q42 Filter
variable (hap : M.a*M.b=1)

include hap in
theorem generator : IsPrimitiveRoot M.a M.h := by
  have hb : M.b=M.a⁻¹ := eq_inv_of_mul_eq_one_right hap
  refine ⟨M.roots.1,fun j he => M.rel.mpr ⟨he,?_⟩⟩
  rw [hb,inv_pow,he,inv_one]

def top (k : ℕ) := M.q w g (M.a^k) false
def bot (k : ℕ) := M.q w g (M.a^k) true
def taken (k : ℕ) := M.occ w g (M.a^k)

include hap in
theorem line (k : ℕ) :
    M.taken w g (k+1) ≤ 1 ∧
    M.taken w g (k+1) = M.top w g k + M.top w g (k+2) +
      (if M.rev then M.bot w g (k+1) else M.top w g (k+1)) ∧
    M.taken w g (k+1) = M.bot w g k + M.bot w g (k+2) +
      (if M.rev then M.top w g (k+1) else M.bot w g (k+1)) := by
  refine ⟨M.occ_bound _ _ _,?_,?_⟩
  · have hb : M.b=M.a⁻¹ := eq_inv_of_mul_eq_one_right hap
    unfold taken top bot
    rw [occ,hb,div_inv_eq_mul,← pow_succ,pow_succ,mul_div_cancel_right]
    cases M.rev <;> rfl
  have hb : M.a^(k+1)*M.b=M.a^k := by rw [pow_succ,mul_assoc,hap,mul_one]
  unfold taken top bot
  rw [M.balance,hb,← pow_succ,add_comm (M.q _ _ _ true)]
  cases M.rev <;> rfl

def lit (i : ℕ) := M.top w g i = 1 ∧ M.bot w g i=0

theorem at_lit (hk : M.lit w g k) : M.taken w g k=1 := (M.forks _ _ _ hk.1).1

end Hepta.Mirror.Hub

