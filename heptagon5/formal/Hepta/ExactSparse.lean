module
public import Hepta.MatrixTerm

@[expose] public section
namespace Hepta.Pack
open Complex
open scoped ComplexConjugate


open High
abbrev Exact := List (ℕ × Rad)
namespace Exact

def mergeHead (next : Exact → Exact) (k : ℕ) (u : Rad) : Exact → Exact
  | [] => (k,u)::next []
  | (l,v)::q =>
    if k=l then (k,u.plus v)::next q
    else if k<l then (k,u)::next ((l,v)::q)
    else (l,v)::mergeHead next k u q

def plus : Exact → Exact → Exact
  | [],q => q
  | (k,u)::p,q => mergeHead (plus p) k u q

def scale (N : ℕ) (k : ℕ) (u : Rad) : Exact → Exact
  | [] => []
  | (l,v)::p => (k*l,Rad.times N u v)::scale N k u p

def times (N : ℕ) : Exact → Exact → Exact
  | [],_ => []
  | (k,u)::p,q => plus (scale N k u q) (times N p q)

end Exact


variable {A : Type*} [CommRing A] [Algebra ℂ A]

inductive Represents (z : ℂ) (N : ℕ) (x : Fin 6 → A) : Exact → A → Prop
  | nil : Represents z N x [] 0
  | step {k : ℕ} {u : Rad} {c : ℂ} {a : A} {p : Exact}
      (hk : k ≠ 0) (hc : u.Ok z N c) (hp : Represents z N x p a) :
      Represents z N x ((k,u)::p) (algebraMap ℂ A c*mon x k+a)

namespace Represents
variable {z c : ℂ} {N k : ℕ} {u : Rad} {a b : A} {x : Fin 6 → A} {p q : Exact}

theorem single (hk : k ≠ 0) (hc : u.Ok z N c) :
    Represents z N x [(k,u)] (algebraMap ℂ A c*mon x k) := by
  simpa only [add_zero] using step hk hc (nil (x:=x))

theorem scalar (hc : u.Ok z N c) : Represents z N x [(1,u)] (algebraMap ℂ A c) := by
  simpa using single (x:=x) one_ne_zero hc

theorem var (i : Fin 6) : Represents z N x [(variableKey i,.lit 1)] (x i) := by
  simpa using single (x:=x) (key_ne i) (Rad.Ok.one (z:=z) (N:=N))

theorem plus (h : Represents z N x p a) (g : Represents z N x q b) :
    Represents z N x (Exact.plus p q) (a+b) := by
  induction h generalizing q b with
  | nil => simpa [Exact.plus] using g
  | @step k u c a p hk hc hp ih =>
    rw [Exact.plus,add_assoc]
    induction g with
    | nil => exact step hk hc (ih nil)
    | @step l v t b q hl ht hq ig =>
      rw [Exact.mergeHead]
      split
      · rename_i he
        subst l
        rw [add_left_comm a]
        simpa only [add_mul,map_add,add_assoc] using step hk (hc.plus ht) (ih hq)
      split
      · exact step hk hc (ih (step hl ht hq))
      · rw [add_left_comm a,add_left_comm (algebraMap ℂ A c*_)]
        exact step hl ht ig

theorem scale (hk : k ≠ 0) (hc : u.Ok z N c) (h : Represents z N x p a) :
    Represents z N x (Exact.scale N k u p) (algebraMap ℂ A c*mon x k*a) := by
  induction h with
  | nil => simp only [Exact.scale,mul_zero]; exact nil
  | @step l v t a p hl ht hp ih =>
    rw [Exact.scale]
    convert step (mul_ne_zero hk hl) (hc.times ht) ih using 1
    rw [mon_mul x hk hl,map_mul]
    ring

theorem times (h : Represents z N x p a) (g : Represents z N x q b) :
    Represents z N x (Exact.times N p q) (a*b) := by
  induction h with
  | nil => simp only [Exact.times,zero_mul]; exact nil
  | step hk hc _ ih =>
    rw [Exact.times,add_mul]
    exact (scale hk hc g).plus ih

theorem neg (h : Represents z N x p a) :
    Represents z N x (Exact.scale N 1 (.lit (-1)) p) (-a) := by
  simpa using h.scale one_ne_zero (Rad.Ok.lit (-1))

theorem vanish (h : Represents z N x p a) (hz : IsPrimitiveRoot z 42) (hn : 2 ≤ N)
    (he : x 3 ^ 2 = 0)
    (ht : p.all (fun m => m.1%49 == 0 || m.2.test N)) : a=0 := by
  induction h with
  | nil => rfl
  | @step k u c a p hk hc hp ih =>
    rw [List.all_cons,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at ht
    rw [ih ht.2,add_zero]
    rcases ht.1 with h₁|h₁
    · change k%49=0 at h₁
      obtain ⟨j,hj⟩ := Nat.dvd_of_mod_eq_zero h₁
      have hne : j≠0 := by rintro rfl; simp [hj] at hk
      rw [hj,show 49=(variableKey 3)^2 by decide,mon_mul x (pow_ne_zero _ (key_ne _)) hne,
        mon_pow x (key_ne _),mon_key,he,zero_mul,mul_zero]
    · rw [hc.vanish hz hn h₁,map_zero,zero_mul]

end Represents
end Hepta.Pack


