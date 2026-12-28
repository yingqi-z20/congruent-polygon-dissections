module
public import Hepta.CutForm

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

def symbol (j : ℕ) (A B : ℝ) : ℂ := (A:ℂ)*(M.a:ℂ)^j+B*(M.b:ℂ)^j
def parity : ℂ := if M.rev then -1 else 1

theorem sign_zero (hj : M.F.D.agrees j) :
    (M.a:ℂ)^j+(M.b:ℂ)^j+M.parity=0 := by
  have he := M.coincide.mp hj
  cases h : M.rev <;> simp [center,parity,h] at he ⊢
  · exact he
  rw [he]; norm_num

theorem derivative {A B : ℝ} (h : M.Opened w g A B) (hj : M.F.D.agrees j) :
    M.symbol j A B * M.slice w g j false =
      -conj (M.symbol j A B) * M.slice w g j true := by
  obtain ⟨P,h₁,h₂⟩ := h
  let F (z : Circle → ℕ) := Cycle.fourier (m:=M.h) j (fun x => (P x.val:ℂ)*z x.val)
  let X (b : Bool) := fun x => M.q w g x b
  have he : F (fun x => X false (x/M.a)) + F (fun x => X false (x/M.b)) + F (X M.rev) =
            F (fun x => X true (x*M.a)) + F (fun x => X true (x*M.b)) + F (X (!M.rev)) := by
    unfold F
    rw [← map_add,← map_add,← map_add,← map_add]
    congr 1
    funext x
    simp only [X,Pi.add_apply,← mul_add,← Nat.cast_add]
    rw [← M.balance,occ]
  change _ + _ + M.weightSum w g j M.rev P = _ + _ + M.weightSum w g j (!M.rev) P at he
  dsimp only [F,X] at he
  rw [M.up_sum w g h₁ (.inl rfl) M.roots.1,M.up_sum w g h₂ (.inr rfl) M.roots.2.1,
    M.down_sum w g h₁ (.inl rfl) M.roots.1,M.down_sum w g h₂ (.inr rfl) M.roots.2.1] at he
  have hf := M.sign_zero hj
  have ht := congrArg (starRingEnd ℂ) hf
  rw [map_add,map_add,map_zero,map_pow,map_pow,← inv_eq_conj (Circle.norm_coe _),
    ← inv_eq_conj (Circle.norm_coe _),inv_pow,inv_pow] at ht
  rw [symbol,map_add,map_mul,map_mul,conj_ofReal,conj_ofReal,map_pow,map_pow,
    ← inv_eq_conj (Circle.norm_coe _),← inv_eq_conj (Circle.norm_coe _),inv_pow,inv_pow]
  cases hr : M.rev <;> simp only [parity,hr,Bool.not_true,Bool.not_false,
    Bool.false_eq_true,ite_false,ite_true,map_neg,map_one] at he hf ht <;>
    linear_combination he - M.weightSum w g j false P * hf + M.weightSum w g j true P * ht

end Hepta.Mirror.Hub

