module
public import Hepta.TipEnds

@[expose] public section
noncomputable section
namespace Hepta.Mirror.Hub
open Complex Jet
open scoped ComplexConjugate

open Gr
variable {M : Hub} {j k : ℕ}

open Petal
open scoped Classical
variable {p : ℂ} (w : Germ M.L p) (g : Iso)

open Gap

open Mix Q42
open Filter hiding pi
open Real (pi)

variable {x y : ℝ}
open Mix.Play


variable {t r l : ℝ} {d : Circle}


/-- The two outer vertices exclude short turns of opposite signs. -/
theorem Pin.edge (a : M.Pin t) (b : M.Pin (t+2/7)) (hc : 0<M.c) (hn : ¬M.E 112 0)
    {i : ℕ} (hi : i<3) (h : M.Pin (t+(i:ℝ)/7))
    {v : Germ M.L (M.crest (t+(i:ℝ)/7))}
    (hv : M.q v (M.L.f 0).symm (tick l) false=1) (n : ℤ) :
    ¬ (0<(1-i:ℝ)*(l-n) ∧ (1-i:ℝ)*(l-n)<1/14) := by
  rintro ⟨hl,hu⟩
  have he := a.ends b hc hn hl hu
  have hp := h.chord hv
  interval_cases i
  · norm_num [minus_int] at he hp
    exact he.1 hp
  · norm_num at hl
  · have hn' : -((1-((2:ℕ):ℝ))*(l-n))=l-n := by push_cast;ring
    have hh := he.2
    rw [hn',minus_int] at hh
    norm_num at hp hh
    exact hh hp

end Hepta.Mirror.Hub
