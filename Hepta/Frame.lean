module
public import Hepta.SquareBasis

@[expose] public section
namespace Hepta.Pack
open Complex
open scoped ComplexConjugate


open High Q42

structure Trio where
  r : NumK
  s : NumK
  t : NumK
  tip : Bool
  deriving DecidableEq

/-- Three affine coordinates on the linear solution space, and one
distinguished shift which also samples its nilpotent normal direction. -/
structure Frame where
  N : ℕ
  a : Fin 6
  b : Fin 6
  c : Fin 6
  d : Fin 6
  vec : Fin 6 → Trio

namespace Trio
variable {A : Type*} [CommRing A] [Algebra ℂ A] {z : ℂ}

noncomputable def val (q : Trio) (z r s t : ℂ) :=
  q.r.val z * r + q.s.val z * s + q.t.val z * t
noncomputable def point (q : Trio) (z r s t : ℂ) (e : A) : A :=
  algebraMap ℂ A (q.val z r s t) + if q.tip then e else 0

def leg (N : ℕ) (i : Fin 6) (a : NumK) : Exact :=
  if a = .zero then [] else [(variableKey i,a.hi N)]

def terms (N : ℕ) (q : Trio) : Exact :=
  Exact.plus (Exact.plus (Exact.plus (leg N 0 q.r) (leg N 1 q.s)) (leg N 2 q.t))
    (if q.tip then [(variableKey 3,.lit 1)] else [])

theorem leg_ok (hz : IsPrimitiveRoot z 42) (N : ℕ) (x : Fin 6 → A) (i : Fin 6) (a : NumK) :
    Represents z N x (leg N i a) (algebraMap ℂ A (a.val z)*x i) := by
  rw [leg]
  split
  · rename_i h
    simp only [h,NumK.val,NumK.zero,zval,zero_div,map_zero,zero_mul]
    exact .nil
  · simpa only [mon_key] using Represents.single (x:=x) (key_ne i) (a.hi_ok hz N)

noncomputable def args (r s t : ℂ) (e : A) : Fin 6 → A :=
  ![algebraMap ℂ A r,algebraMap ℂ A s,algebraMap ℂ A t,e,0,0]

theorem terms_ok (hz : IsPrimitiveRoot z 42) (N : ℕ) (r s t : ℂ) (e : A) (q : Trio) :
    Represents z N (args r s t e) (q.terms N) (q.point z r s t e) := by
  have h := leg_ok hz N (args r s t e)
  rw [point,val,map_add,map_add,map_mul,map_mul,map_mul]
  refine (((h 0 q.r).plus (h 1 q.s)).plus (h 2 q.t)).plus ?_
  cases hq : q.tip
  · exact .nil
  · exact Represents.var 3

end Trio
namespace Frame

def check (b : Frame) : Bool := decide (
  2 ≤ b.N ∧
  b.vec b.a = ⟨.one,.zero,.zero,false⟩ ∧ b.vec b.b = ⟨.zero,.one,.zero,false⟩ ∧
  b.vec b.c = ⟨.zero,.zero,.one,false⟩ ∧ (b.vec b.d).tip = true)

def sub (b : Frame) (i : Fin 6) := (b.vec i).terms b.N
def test (b : Frame) := Term.subsTest b.N b.sub

theorem build {b : Frame} (hc : b.check) {z : ℂ} (hz : IsPrimitiveRoot z 42)
    (x : Fin 6 → ℂ) :
    ∃ (A : Type) (_ : CommRing A) (_ : Algebra ℂ A) (y : Fin 6 → A) (f : A →ₗ[ℂ] ℂ),
      f 1 = 1 ∧ y b.a = algebraMap ℂ A (x b.a) ∧ y b.b = algebraMap ℂ A (x b.b) ∧
      y b.c = algebraMap ℂ A (x b.c) ∧ f (y b.d) = x b.d ∧
      (∀ u, b.test u → Pairing z x y u.bottom (u.ev z x) 0) := by
  rw [check,decide_eq_true_eq] at hc
  obtain ⟨hn,ha,hb,hc,hd⟩ := hc
  obtain ⟨A,_,_,e,f,he,hf,hm⟩ :=
    tangent (x b.d - (b.vec b.d).val z (x b.a) (x b.b) (x b.c))
  let y := fun i => (b.vec i).point z (x b.a) (x b.b) (x b.c) e
  refine ⟨A,inferInstance,inferInstance,y,f,hf,?_,?_,?_,?_,?_⟩
  · simp [y,ha,Trio.point,Trio.val,NumK.val,NumK.den,NumK.zero,NumK.one,zval]
  · simp [y,hb,Trio.point,Trio.val,NumK.val,NumK.den,NumK.zero,NumK.one,zval]
  · simp [y,hc,Trio.point,Trio.val,NumK.val,NumK.den,NumK.zero,NumK.one,zval]
  · simp only [y,Trio.point,hd,ite_true,map_add,scalar_image hf,hm]; ring
  · intro u hu
    have h : ∀ i, Represents z b.N (Trio.args (x b.a) (x b.b) (x b.c) e) (b.sub i) (y i) :=
      fun i => Trio.terms_ok hz _ _ _ _ _ _
    exact Term.subs_checked hz h hn he x hu

end Frame
end Hepta.Pack
