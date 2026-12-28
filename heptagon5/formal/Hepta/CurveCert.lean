module
public import Hepta.CycloData

@[expose] public section
namespace Hepta.Pack
open Complex
open scoped ComplexConjugate


open Polynomial High

/-- Coefficients are stored with the sign that replaces the leading power.
The element defining the curve is the class of X, even if the modulus is
reducible or has multiple roots. -/
structure Curve where
  N : ℕ
  a : Fin 6
  b : Fin 6
  rel : List NumK
  val : Fin 6 → List NumK

namespace Curve

def chart (c : Curve) : Chart := ⟨c.rel.length,c.a,c.b⟩
def reduction (c : Curve) : High.Seq := c.rel.map (NumK.hi c.N)
def sub (c : Curve) (i : Fin 6) : High.Seq := (c.val i).map (NumK.hi c.N)
def check (c : Curve) : Bool :=
  decide (2≤c.N ∧ c.val c.a = [.one] ∧ (1<c.rel.length → c.val c.b = [.zero,.one]))

noncomputable def elem (z : ℂ) : List NumK → ℂ[X]
  | [] => 0
  | t::l => Polynomial.C (t.val z) + Polynomial.X * elem z l

theorem deg (z : ℂ) (l : List NumK) : (elem z l).degree < l.length := by
  induction l with
  | nil => simp [elem]
  | cons t l ih =>
    rw [elem,List.length_cons,Nat.cast_add,Nat.cast_one]
    apply lt_of_le_of_lt (degree_add_le ..)
    apply max_lt
    · exact lt_of_le_of_lt degree_C_le (by exact_mod_cast (Nat.zero_lt_succ l.length))
    · apply lt_of_le_of_lt (degree_mul_le ..)
      rw [degree_X,add_comm]
      exact WithBot.add_lt_add_right (by simp) ih

variable {A : Type*} [CommRing A] [Algebra ℂ A] {z : ℂ}

theorem eval_ok (hz : IsPrimitiveRoot z 42) (N : ℕ) (X : A) (l : List NumK) :
    High.Seq.Ok z N X (l.map (NumK.hi N)) (aeval X (elem z l)) := by
  induction l with
  | nil => rw [elem,map_zero]; exact .nil
  | cons t l ih =>
    rw [List.map_cons,elem,map_add,map_mul,aeval_C,aeval_X]
    exact .cons (NumK.hi_ok hz _ _) ih

structure Realization (c : Curve) (z : ℂ) (X : A) (y : Fin 6 → A) : Prop where
  big : 2 ≤ c.N
  curve : c.chart.Model y
  rule : High.Seq.Ok z c.N X c.reduction (X^c.reduction.length)
  coords : ∀ i, High.Seq.Ok z c.N X (c.sub i) (y i)

theorem build {c : Curve} (hz : IsPrimitiveRoot z 42) (hc : c.check) :
    ∃ (A : Type) (_ : CommRing A) (_ : Algebra ℂ A) (X : A) (y : Fin 6 → A),
      Realization c z X y := by
  rw [check,decide_eq_true_eq] at hc
  let g : ℂ[X] := Polynomial.X^c.rel.length - elem z c.rel
  have hg : g.Monic := monic_X_pow_sub (deg z c.rel)
  have hdeg : g.natDegree = c.rel.length := by
    apply natDegree_eq_of_degree_eq_some
    unfold g
    rw [degree_sub_eq_left_of_degree_lt (by rw [degree_X_pow]; exact deg _ _),
      degree_X_pow]
  let X := AdjoinRoot.root g
  let y := fun i => aeval X (elem z (c.val i))
  refine ⟨AdjoinRoot g, inferInstance, inferInstance,X,y,hc.1,?_,?_,fun i => eval_ok hz _ X _⟩
  · refine ⟨AdjoinRoot.powerBasis' hg,?_,?_,?_⟩
    · rw [AdjoinRoot.powerBasis'_dim,hdeg]; rfl
    · change aeval X (elem z (c.val c.a))=1
      rw [hc.2.1]
      simp [elem]
    · intro h
      change aeval X (elem z (c.val c.b))=_
      rw [hc.2.2 h,AdjoinRoot.powerBasis'_gen]
      simp [elem,X]
  · have h : aeval X g = 0 := by rw [AdjoinRoot.aeval_eq,AdjoinRoot.mk_self]
    change aeval X (Polynomial.X^c.rel.length-elem z c.rel)=0 at h
    rw [map_sub,map_pow,aeval_X,sub_eq_zero] at h
    rw [reduction,List.length_map,h]
    exact eval_ok hz _ X _

end Curve
end Hepta.Pack

