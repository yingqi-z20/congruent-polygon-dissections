module
public import Hepta.Rows337
public import Hepta.FactorCode
public import Hepta.Launch

@[expose] public section
namespace Hepta.Q84
open Complex Jet
open scoped ComplexConjugate

open Pack (mon variableKey mon_key key_ne mon_mul)

abbrev Sparse := List (ℕ × ℕ)
namespace Sparse

/-- Merge a sorted list with a row having a fixed leading term. Correctness
does not require ordering. Sorting only keeps the reduction small. -/
def mergeHead (next : Sparse → Sparse) (k u : ℕ) : Sparse → Sparse
  | [] => (k,u)::next []
  | (l,v)::q =>
    if k=l then (k,(u+v)%337)::next q
    else if k<l then (k,u)::next ((l,v)::q)
    else (l,v)::mergeHead next k u q

def plus : Sparse → Sparse → Sparse
  | [],q => q
  | (k,u)::p,q => mergeHead (plus p) k u q

def scale (k u : ℕ) : Sparse → Sparse
  | [] => []
  | (l,v)::p => (k*l,(u*v)%337)::scale k u p

def times : Sparse → Sparse → Sparse
  | [],_ => []
  | (k,u)::p,q => plus (scale k u q) (times p q)

end Sparse

/-- One polynomial over the complex coefficients, stored via their residues. -/
inductive Eval (z : ℂ) (x : Fin 6 → ℂ) : Sparse → ℂ → Prop
  | nil : Eval z x [] 0
  | step {k u : ℕ} {c a : ℂ} {p : Sparse}
      (hk : k ≠ 0) (hc : Red z c u) (hp : Eval z x p a) :
      Eval z x ((k,u)::p) (c*mon x k+a)

namespace Eval
variable {z a d c : ℂ} {x : Fin 6 → ℂ} {k u : ℕ} {p q : Sparse}

theorem single (hk : k ≠ 0) (hc : Red z c u) :
    Eval z x [(k,u)] (c*mon x k) := by
  simpa only [add_zero] using step hk hc (nil (x:=x))

theorem scalar (hc : Red z c u) :
    Eval z x [(1,u)] c := by
  simpa using single (x:=x) one_ne_zero hc

theorem variableAt (i : Fin 6) : Eval z x [(variableKey i,1)] (x i) := by
  simpa using single (x:=x) (key_ne i) (Red.natural z 1)

theorem plus (h : Eval z x p a) (g : Eval z x q d) :
    Eval z x (Sparse.plus p q) (a+d) := by
  induction h generalizing q d with
  | nil => simpa [Sparse.plus] using g
  | @step k u c a p hk hc hp ih =>
    rw [Sparse.plus,add_assoc]
    induction g with
    | nil => exact step hk hc (ih nil)
    | @step l v t d q hl ht hq ig =>
      rw [Sparse.mergeHead]
      split
      · rename_i he
        subst l
        have hct : Red z (c+t) ((u+v)%337:ℕ) := by
          rw [ZMod.natCast_mod,Nat.cast_add]
          exact hc.add ht
        rw [add_left_comm a]
        simpa only [add_mul,add_assoc] using step hk hct (ih hq)
      split
      · exact step hk hc (ih (step hl ht hq))
      · rw [add_left_comm a,add_left_comm (c*_)]
        exact step hl ht ig

theorem scale (hk : k ≠ 0) (hc : Red z c u) (h : Eval z x p a) :
    Eval z x (Sparse.scale k u p) (c*mon x k*a) := by
  induction h with
  | nil => simp only [Sparse.scale,mul_zero]; exact nil
  | @step l v t a p hl ht hp ih =>
    have hct : Red z (c*t) ((u*v)%337:ℕ) := by
      rw [ZMod.natCast_mod,Nat.cast_mul]
      exact hc.mul ht
    rw [Sparse.scale]
    convert step (mul_ne_zero hk hl) hct ih using 1
    · rw [mon_mul x hk hl]; ring

theorem times (h : Eval z x p a) (g : Eval z x q d) :
    Eval z x (Sparse.times p q) (a*d) := by
  induction h with
  | nil => simp only [Sparse.times,zero_mul]; exact nil
  | step hk hc _ ih =>
    rw [Sparse.times,add_mul]
    exact (scale hk hc g).plus ih

end Eval
end Hepta.Q84



