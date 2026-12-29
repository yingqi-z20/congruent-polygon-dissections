module
public import Hepta.Seven84

@[expose] public section
namespace Hepta.Q84
open Complex Jet
open scoped ComplexConjugate

open Mirror

structure Expr where
  rows : Sparse

namespace Expr
instance : Zero Expr := ⟨⟨[]⟩⟩
instance : One Expr := ⟨⟨[(1,1)]⟩⟩
instance : Add Expr := ⟨fun e f => ⟨Sparse.plus e.rows f.rows⟩⟩
instance : Mul Expr := ⟨fun e f => ⟨Sparse.times e.rows f.rows⟩⟩
instance : Neg Expr := ⟨fun e => ⟨Sparse.scale 1 336 e.rows⟩⟩
instance : Sub Expr := ⟨fun e f => e + -f⟩

def num (n : ℕ) : Expr := ⟨[(1,n)]⟩
def var (i : Fin 6) : Expr := ⟨[(Pack.variableKey i,1)]⟩
def exp (t : Expr) : ℕ → Expr
  | 0 => 1
  | k+1 => exp t k * t

def At (z : ℂ) (x : Fin 6 → ℂ) (t : Expr) (a : ℂ) := Eval z x t.rows a

namespace At
variable {t u : Expr} {z a b : ℂ} {x : Fin 6 → ℂ}

theorem zero (z x) : At z x 0 0 := Eval.nil
theorem one (z x) : At z x 1 1 := Eval.scalar (by rw [Nat.cast_one];exact Red.one z)
theorem num {n : ℕ} (x) (h : Red z a n) : At z x (.num n) a := Eval.scalar h
theorem var (z x i) : At z x (.var i) (x i) := Eval.variableAt i
theorem add (h : At z x t a) (g : At z x u b) : At z x (t+u) (a+b) := Eval.plus h g
theorem mul (h : At z x t a) (g : At z x u b) : At z x (t*u) (a*b) := Eval.times h g
theorem neg (h : At z x t a) : At z x (-t) (-a) := by
  have hc : Red z (-1) (↑(336:ℕ)) := by rw [show ((336:ℕ):F) = -1 by decide]; exact (Red.one z).neg
  simpa [At,show (-t).rows=Sparse.scale 1 336 t.rows from rfl] using Eval.scale one_ne_zero hc h
theorem sub (h : At z x t a) (g : At z x u b) : At z x (t-u) (a-b) := by
  rw [sub_eq_add_neg];exact h.add g.neg

theorem exp (h : At z x t a) (k : ℕ) : At z x (t.exp k) (a^k) := by
  induction k with
  | zero => rw [pow_zero];exact one _ _
  | succ k ih => rw [pow_succ];exact ih.mul h

theorem half (z x) : At z x (.num 169) (2:ℂ)⁻¹ := by
  apply num
  have h : ((169:ℕ):F) = (2:F)⁻¹ := by
    apply eq_inv_of_mul_eq_one_right;decide +kernel
  rw [h]
  have he := Red.natural z 2
  rw [Nat.cast_ofNat,Nat.cast_ofNat] at he
  obtain ⟨P,Q,hq,h₁,h₂⟩ := he
  have ha : (2:ℂ)≠0 := by norm_num
  exact ⟨Q,P,h₂ ▸ mul_ne_zero (by decide : (2:F)≠0) hq,
    by rw [← h₁,inv_mul_cancel_left₀ ha],by rw [← h₂,inv_mul_cancel_left₀ (by decide : (2:F)≠0)]⟩

end At
end Expr

abbrev Vec := Bool → Expr
def duoE (a b : Expr) : Vec := fun i => if i then b else a
def scaleE (e : Expr) (v : Vec) : Vec := fun i => e * v i

def Read (z : ℂ) (x : Fin 6 → ℂ) (v : Vec) (y : Duo) := ∀ i, Expr.At z x (v i) (y i)

namespace Read
variable {a b : Expr} {v w : Vec} {z c d : ℂ} {x : Fin 6 → ℂ} {y t : Duo}
theorem pair (h : Expr.At z x a c) (g : Expr.At z x b d) : Read z x (duoE a b) (duo c d) := by
  rintro (_|_)
  exact h
  exact g
theorem zero (z x) : Read z x 0 0 := fun _ => .zero _ _
theorem add (h : Read z x v y) (g : Read z x w t) : Read z x (v+w) (y+t) :=
  fun i => (h i).add (g i)
theorem neg (h : Read z x v y) : Read z x (-v) (-y) := fun i => (h i).neg
theorem scale (h : Read z x v y) (g : Expr.At z x a c) : Read z x (scaleE a v) (c • y) :=
  fun i => g.mul (h i)
end Read

end Hepta.Q84

