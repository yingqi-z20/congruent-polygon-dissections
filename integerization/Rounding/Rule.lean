module

public import Rounding.Choose
public import Rounding.Cover
public import Rounding.PrepareBasic
public import Rounding.MeasureBasic
public import Rounding.Atlas
public import Rounding.Scale

@[expose] public section

/-! The local algorithm, separated from the real-valued existence witnesses.
A window is specified by the *source* positions of its edges. Extra margins
in the estimates allow every destination to lie one edge farther out. -/

noncomputable section
namespace Rounding
open scoped Classical
open Graph

variable {V E : Type} {d B L C : ℕ} {G : Graph V E}

structure Labels (V E : Type) (B C : ℕ) where
  temp : V → Fin C
  port : E → Fin B

def Labels.edge (t : Labels V E B C) (G : Graph V E) (e : E) : Fin C × Fin B :=
  (t.temp (G.src e), t.port e)

namespace Atlas
variable (A : Atlas G d B) (t : Labels V E B C)

structure Proper (L : ℕ) : Prop where
  paint : Cover.Initial A.ρ t.temp B L
  ports : ∀ e e', G.src e = G.src e' → t.port e = t.port e' → e = e'

def optimize (L : ℕ) (p : Size) (f : E → ℝ) (c : V) : E → ℝ :=
  let q := A.verts c (core B L)
  let a := A.edges c (core B L+B^2)
  let s := A.edges c (core B L+p.w)
  G.chooseFlow s f (lower a f) (upper a f)
    (G.measure q (A.π c) p.r) (tests d (p.extent B L) p.r) (t.edge G)

def active (L i : ℕ) (c : V) : Prop :=
  ∃ j : Fin (Cover.J B d), j.val = i ∧ Cover.colour B d L A.ρ t.temp c = some j

def batch (L i : ℕ) (p : Size) (f : E → ℝ) (e : E) : ℝ :=
  if h : ∃ c, A.active t L i c ∧ e ∈ A.edges c (core B L+p.w) then
    A.optimize t L p f h.choose e
  else f e

/-- Apply the first n colours in order. -/
def run (L : ℕ) (p : ℕ → Size) (f : E → ℝ) : ℕ → E → ℝ
  | 0 => f
  | i+1 => A.batch t L i (p i) (run L p f i)

def roundFlow (L : ℕ) (p : ℕ → Size) (f : E → ℝ) : E → ℝ :=
  A.run t L p f (Cover.J B d)

end Atlas
end Rounding
