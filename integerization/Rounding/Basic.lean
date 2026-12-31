module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Pi.Interval
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum

@[expose] public section

/-! Reference orientations, finite tests for conservation and integral lattice boxes. -/

noncomputable section
namespace Rounding

/-- Edge identities are retained, including parallel edges and loops. -/
structure Graph (V E : Type) where
  src : E → V
  dst : E → V

variable {V E : Type} {d : ℕ}

/-- On a finite window, a change of flow preserves all divergences precisely
when it annihilates the coboundary of every vertex potential. -/
def Graph.Bal (G : Graph V E) (s : Finset E) (z : E → ℝ) : Prop :=
  ∀ p : V → ℝ, ∑ e ∈ s, z e * (p (G.dst e) - p (G.src e)) = 0

def IsIntOn (s : Finset E) (f : E → ℝ) : Prop :=
  ∀ e ∈ s, ∃ n : ℤ, f e = n

abbrev Grid (d : ℕ) := Fin d → ℤ

/-- Closed cube of integral radius, including both endpoints in each coordinate. -/
def box (x : Grid d) (r : ℕ) : Finset (Grid d) :=
  Finset.Icc (fun i => x i - (r : ℤ)) (fun i => x i + (r : ℤ))

@[simp] theorem mem_box {x y : Grid d} {r : ℕ} :
    y ∈ box x r ↔ ∀ i, |y i - x i| ≤ (r : ℤ) := by
  rw [box, Finset.mem_Icc, Pi.le_def, Pi.le_def, ← forall_and]
  exact forall_congr' fun i => by rw [abs_le]; omega

@[simp] theorem card_box (x : Grid d) (r : ℕ) :
    (box x r).card = (2*r+1)^d := by
  rw [box, Pi.card_Icc]
  have h (i : Fin d) :
      (Finset.Icc (x i - (r : ℤ)) (x i + (r : ℤ))).card = 2*r+1 := by
    rw [Int.card_Icc]; omega
  simp only [h, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
end Rounding
