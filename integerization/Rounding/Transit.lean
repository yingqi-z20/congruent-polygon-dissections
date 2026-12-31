module

public import Rounding.Basic

@[expose] public section

/-! Lifting and averaging on the integer lattice. -/
noncomputable section
namespace Rounding
open scoped Classical

variable {V E : Type} {d : ℕ}

def unit (j : Fin d) : Grid d := Pi.single j 1

def liftBound (B d : ℕ) : ℕ := B*d*B+B+B^2+1

def vol (d r : ℕ) : ℕ := (2*r+1)^d

/-- Average over two independent translations. -/
def avg₂ (r : ℕ) (b : Grid d → ℝ) : ℝ :=
  (∑ v ∈ box (0 : Grid d) r, ∑ w ∈ box (0 : Grid d) r, b (v+w)) /
    (vol d r : ℝ)^2

namespace Graph
variable (G : Graph V E)

/-- Boundary equal to the difference of two given points. -/
def Chain (S : Finset E) (w : E → ℝ) (x y : V) : Prop :=
  ∀ p : V → ℝ, ∑ e ∈ S, w e * (p (G.dst e) - p (G.src e)) = p y - p x

/-- Coefficient and location bounds, both uniform. -/
def Near (S : Finset E) (π : V → Grid d) (x : Grid d) (C : ℕ) (w : E → ℝ) : Prop :=
  ∀ a ∈ S, |w a| ≤ (C : ℝ) ∧ (w a ≠ 0 → π (G.src a) ∈ box x C)

def lifted (π : V → Grid d) (B : ℕ) (U : E → Grid d → Fin d → ℝ)
    (T : Grid d → Fin d → E → ℝ) (e : E) (t : Grid d) (a : E) : ℝ :=
  ∑ u ∈ box (0 : Grid d) B, ∑ j : Fin d, U e u j * T (π (G.src e) + u + t) j a

def smooth (s : Finset E) (r : ℕ) (z : E → ℝ) (L : E → Grid d → E → ℝ)
    (a : E) : ℝ :=
  avg₂ r (fun t => ∑ e ∈ s, z e * L e t a)

def moment (s : Finset E) (π : V → Grid d) (r : ℕ) (z : E → ℝ)
    (x : Grid d) (j : Fin d) : ℝ :=
  ∑ e ∈ s, if π (G.src e) ∈ box x r then
    z e * ((π (G.dst e) j : ℝ) - (π (G.src e) j : ℝ)) else 0

/-- Short balanced changes. Each summand is local, and cancellation
between summands does not reduce the congestion charge. -/
def Packed (S : Finset E) (π : V → Grid d) (R : ℕ) (M : ℝ) (z : E → ℝ) : Prop :=
  ∃ (n : ℕ) (a : Fin n → E → ℝ),
    (∀ i, G.Bal S (a i)) ∧
    (∀ i, ∀ e ∈ S, ∀ e' ∈ S, a i e ≠ 0 → a i e' ≠ 0 →
      π (G.src e') ∈ box (π (G.src e)) R) ∧
    (∀ e ∈ S, ∑ i, a i e = z e) ∧
    (∀ e ∈ S, ∑ i, |a i e| ≤ M)
end Graph
end Rounding
