module
public import Hepta.FactorCode

@[expose] public section
namespace Hepta.Pack
open Complex
open scoped ComplexConjugate


abbrev Sparse := List (ℕ × ℕ)
namespace Sparse

/-- Merge a sorted list with a row having a fixed leading term. Correctness
does not require ordering. Sorting only keeps the reduction small. -/
def mergeHead (next : Sparse → Sparse) (k u : ℕ) : Sparse → Sparse
  | [] => (k,u)::next []
  | (l,v)::q =>
    if k=l then (k,(u+v)%43)::next q
    else if k<l then (k,u)::next ((l,v)::q)
    else (l,v)::mergeHead next k u q

def plus : Sparse → Sparse → Sparse
  | [],q => q
  | (k,u)::p,q => mergeHead (plus p) k u q

def scale (k u : ℕ) : Sparse → Sparse
  | [] => []
  | (l,v)::p => (k*l,(u*v)%43)::scale k u p

def times : Sparse → Sparse → Sparse
  | [],_ => []
  | (k,u)::p,q => plus (scale k u q) (times p q)

end Sparse

variable {A : Type*} [CommRing A] [Algebra ℂ A]

/-- The same linear combination of monomials in two characteristic-zero
algebras, and its coefficients at the finite place. A zero residue does
not imply that a summand can be deleted. -/
inductive Pairing (z : ℂ) (x : Fin 6 → ℂ) (y : Fin 6 → A) : Sparse → ℂ → A → Prop
  | nil : Pairing z x y [] 0 0
  | step {k u : ℕ} {c a : ℂ} {b : A} {p : Sparse}
      (hk : k ≠ 0) (hc : Red z c u) (hp : Pairing z x y p a b) :
      Pairing z x y ((k,u)::p) (c*mon x k+a) (algebraMap ℂ A c*mon y k+b)

namespace Pairing
variable {z a d c : ℂ} {b e : A} {x : Fin 6 → ℂ} {y : Fin 6 → A}
    {k u : ℕ} {p q : Sparse}

theorem single (hk : k ≠ 0) (hc : Red z c u) :
    Pairing z x y [(k,u)] (c*mon x k) (algebraMap ℂ A c*mon y k) := by
  simpa only [add_zero] using step hk hc (nil (x:=x) (y:=y))

theorem scalar (hc : Red z c u) :
    Pairing z x y [(1,u)] c (algebraMap ℂ A c) := by
  simpa using single (x:=x) (y:=y) one_ne_zero hc

theorem variableAt (i : Fin 6) : Pairing z x y [(variableKey i,1)] (x i) (y i) := by
  simpa using single (x:=x) (y:=y) (key_ne i) (Red.natural z 1)

theorem plus (h : Pairing z x y p a b) (g : Pairing z x y q d e) :
    Pairing z x y (Sparse.plus p q) (a+d) (b+e) := by
  induction h generalizing q d e with
  | nil => simpa [Sparse.plus] using g
  | @step k u c a b p hk hc hp ih =>
    rw [Sparse.plus,add_assoc,add_assoc]
    induction g with
    | nil => exact step hk hc (ih nil)
    | @step l v t d e q hl ht hq ig =>
      rw [Sparse.mergeHead]
      split
      · rename_i he
        subst l
        have hct : Red z (c+t) ((u+v)%43:ℕ) := by
          rw [ZMod.natCast_mod,Nat.cast_add]
          exact hc.add ht
        rw [add_left_comm a,add_left_comm b]
        simpa only [add_mul,map_add,add_assoc] using step hk hct (ih hq)
      split
      · exact step hk hc (ih (step hl ht hq))
      · rw [add_left_comm a,add_left_comm b,add_left_comm (c*_),
          add_left_comm (algebraMap ℂ A c*_)]
        exact step hl ht ig

theorem scale (hk : k ≠ 0) (hc : Red z c u) (h : Pairing z x y p a b) :
    Pairing z x y (Sparse.scale k u p) (c*mon x k*a) (algebraMap ℂ A c*mon y k*b) := by
  induction h with
  | nil => simp only [Sparse.scale,mul_zero]; exact nil
  | @step l v t a b p hl ht hp ih =>
    have hct : Red z (c*t) ((u*v)%43:ℕ) := by
      rw [ZMod.natCast_mod,Nat.cast_mul]
      exact hc.mul ht
    rw [Sparse.scale]
    convert step (mul_ne_zero hk hl) hct ih using 1
    · rw [mon_mul x hk hl]; ring
    · rw [mon_mul y hk hl,map_mul]; ring

theorem times (h : Pairing z x y p a b) (g : Pairing z x y q d e) :
    Pairing z x y (Sparse.times p q) (a*d) (b*e) := by
  induction h with
  | nil => simp only [Sparse.times,zero_mul]; exact nil
  | step hk hc _ ih =>
    rw [Sparse.times,add_mul,add_mul]
    exact (scale hk hc g).plus ih

end Pairing
end Hepta.Pack


