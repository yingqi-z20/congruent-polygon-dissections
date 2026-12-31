module

public import Rounding.Basic

@[expose] public section

/-! A directed walk remembers edge identities. Only edges whose two
endpoints lie in the core have positive length. -/

noncomputable section
namespace Rounding.Graph
open scoped Classical

variable {V E : Type} (G : Graph V E)

def orient (h : E → ℝ) : Graph V E where
  src e := if h e < 0 then G.dst e else G.src e
  dst e := if h e < 0 then G.src e else G.dst e

inductive Walk (s : Finset E) : V → V → List E → Prop
  | nil (x : V) : Walk s x x []
  | cons {e : E} {y : V} {p : List E} (he : e ∈ s)
      (hp : Walk s (G.dst e) y p) : Walk s (G.src e) y (e :: p)

def inner (q : Finset V) (e : E) : Prop := G.src e ∈ q ∧ G.dst e ∈ q

def count (q : Finset V) (p : List E) : ℕ :=
  (p.filter fun e => decide (G.inner q e)).length

@[simp] theorem orient_inner (h : E → ℝ) (q : Finset V) (e : E) :
    (G.orient h).inner q e ↔ G.inner q e := by
  unfold inner orient
  dsimp only
  split <;> simp [and_comm]

@[simp] theorem count_nil (q : Finset V) : G.count q [] = 0 := rfl

theorem count_cons (q : Finset V) (e : E) (p : List E) :
    G.count q (e :: p) = (if G.inner q e then 1 else 0) + G.count q p := by
  by_cases h : G.inner q e <;> simp [count, h, Nat.add_comm]

@[simp] theorem count_append (q : Finset V) (p r : List E) :
    G.count q (p ++ r) = G.count q p + G.count q r := by
  simp [count]

@[simp] theorem orient_count (h : E → ℝ) (q : Finset V) (p : List E) :
    (G.orient h).count q p = G.count q p := by
  induction p with
  | nil => rfl
  | cons e p ih => rw [count_cons, count_cons, ih, orient_inner]

variable {G} {s : Finset E} {x y z : V} {p r : List E}

theorem Walk.append (hp : G.Walk s x y p) (hr : G.Walk s y z r) :
    G.Walk s x z (p ++ r) := by
  induction hp with
  | nil => exact hr
  | cons he _ ih => exact .cons he (ih hr)

theorem Walk.mem (hp : G.Walk s x y p) {e : E} (he : e ∈ p) : e ∈ s := by
  induction hp with
  | nil => contradiction
  | cons hf _ ih =>
    rcases List.mem_cons.mp he with rfl | h
    · exact hf
    · exact ih h

end Rounding.Graph
