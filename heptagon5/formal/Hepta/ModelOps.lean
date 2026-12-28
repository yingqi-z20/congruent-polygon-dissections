module
public import Hepta.Radix

@[expose] public section
namespace Hepta.High
open Complex
open scoped ComplexConjugate


abbrev Seq := List Rad

namespace Seq

def plus : Seq → Seq → Seq
  | [],q => q
  | a::p,[] => a::p
  | a::p,b::q => a.plus b :: plus p q

def neg (p : Seq) := p.map Rad.neg

def scale (N : ℕ) (a : Rad) (p : Seq) := p.map (Rad.times N a)

def shift (N : ℕ) (r p : Seq) : Seq :=
  if p.length=r.length ∧ 0 < p.length then
    plus (.lit 0::p.dropLast) (scale N (p.getLastD (.lit 0)) r)
  else .lit 0::p

def times (N : ℕ) (r : Seq) : Seq → Seq → Seq
  | [],_ => []
  | a::p,q => plus (scale N a q) (if p.isEmpty then [] else shift N r (times N r p q))

def test (N : ℕ) (p : Seq) : Bool := p.all (Rad.test N)

variable {A : Type*} [CommRing A] [Algebra ℂ A]

inductive Ok (z : ℂ) (N : ℕ) (X : A) : Seq → A → Prop
  | nil : Ok z N X [] 0
  | cons {a : Rad} {x : ℂ} {p : Seq} {y : A} (h : a.Ok z N x) (hp : Ok z N X p y) :
      Ok z N X (a::p) (algebraMap ℂ A x+X*y)

namespace Ok
variable {X u v : A} {z a : ℂ} {N : ℕ} {c : Rad} {p q r : Seq}

theorem scalar (ha : c.Ok z N a) : Ok z N X [c] (algebraMap ℂ A a) := by
  simpa only [mul_zero,add_zero] using cons ha (nil (X:=X))

theorem plus (h : Ok z N X p u) (g : Ok z N X q v) : Ok z N X (Seq.plus p q) (u+v) := by
  induction h generalizing q v with
  | nil => simpa [Seq.plus] using g
  | cons ha hp ih =>
    cases g with
    | nil => rw [Seq.plus,add_zero]; exact cons ha hp
    | cons hb hq =>
      rw [Seq.plus]
      convert cons (ha.plus hb) (ih hq) using 1
      rw [map_add,mul_add]
      ring

theorem neg (h : Ok z N X p u) : Ok z N X (Seq.neg p) (-u) := by
  induction h with
  | nil => rw [neg_zero]; exact nil
  | cons ha _ ih =>
    simpa only [Seq.neg,List.map_cons,map_neg,mul_neg,neg_add] using cons ha.neg ih

theorem scale (ha : c.Ok z N a) (h : Ok z N X p u) :
    Ok z N X (Seq.scale N c p) (algebraMap ℂ A a*u) := by
  induction h with
  | nil => rw [mul_zero]; exact nil
  | cons hb _ ih =>
    convert cons (ha.times hb) ih using 1
    · rfl
    rw [map_mul,mul_add]
    ring

theorem last (h : Ok z N X p u) (hne : p ≠ []) :
    ∃ x : ℂ, ∃ y : A, (p.getLastD (.lit 0)).Ok z N x ∧ Ok z N X p.dropLast y ∧
      u = y+X^(p.length-1)*algebraMap ℂ A x := by
  induction h with
  | nil => contradiction
  | @cons c a p v ha hp ih =>
    cases p with
    | nil =>
      cases hp
      exact ⟨a,0,ha,nil,by simp⟩
    | cons d l =>
      obtain ⟨x,y,hx,hy,hv⟩ := ih (by simp)
      refine ⟨x,_,?_,cons ha hy,?_⟩
      · simpa [List.getLastD] using hx
      · rw [hv]
        simp only [List.length_cons,Nat.add_sub_cancel,pow_succ' X l.length]
        ring

theorem shift (hr : Ok z N X r (X^r.length)) (h : Ok z N X p u) :
    Ok z N X (Seq.shift N r p) (X*u) := by
  unfold Seq.shift
  split
  · rename_i he
    obtain ⟨x,y,hx,hy,hu⟩ := h.last (List.length_pos_iff.mp he.2)
    convert (cons Rad.Ok.zero hy).plus (scale hx hr) using 1
    rw [hu,map_zero,zero_add,← he.1,mul_add,← mul_assoc,← pow_succ',
      Nat.sub_add_cancel he.2]
    ring
  · simpa using cons Rad.Ok.zero h

theorem times (hr : Ok z N X r (X^r.length)) (h : Ok z N X p u) (g : Ok z N X q v) :
    Ok z N X (Seq.times N r p q) (u*v) := by
  induction h with
  | nil => rw [zero_mul]; exact nil
  | @cons c a p x ha hp ih =>
    rw [Seq.times,add_mul,mul_assoc X]
    apply plus (scale ha g)
    split
    · rename_i he
      have hl := List.isEmpty_iff.mp he
      subst p
      cases hp
      rw [zero_mul,mul_zero]
      exact nil
    · exact shift hr ih

theorem vanish (h : Ok z N X p u) (hz : IsPrimitiveRoot z 42) (hn : 2 ≤ N)
    (ht : Seq.test N p) : u=0 := by
  induction h with
  | nil => rfl
  | cons ha _ ih =>
    rw [Seq.test,List.all_cons,Bool.and_eq_true] at ht
    rw [ha.vanish hz hn ht.1,ih ht.2,map_zero,mul_zero,add_zero]

end Ok
end Seq
end Hepta.High

