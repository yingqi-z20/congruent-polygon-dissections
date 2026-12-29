module
public import Hepta.Observe

@[expose] public section
noncomputable section
namespace Hepta.Diagram
open Complex Jet
open scoped ComplexConjugate


variable {m : ℕ} {g : Fin 5 → Placement} (D : Diagram g m)

def pairAt (j : ℕ) := [j+2,j+4]
def trioAt (j : ℕ) := [j+2,j+4,j+5]

def Singular (j : ℕ) := (D.base j).det = 0 ∧ (D.base j).b ≠ 0
def Regular (j : ℕ) := (D.base j).det ≠ 0

structure PairWindow (j : ℕ) : Prop where
  axis : D.axis=1
  r0 : D.Regular j
  r1 : D.Regular (j+1)
  s2 : D.Singular (j+2)
  r3 : D.Regular (j+3)
  s4 : D.Singular (j+4)
  r5 : D.Regular (j+5)
  r6 : D.Regular (j+6)

structure TrioWindow (j : ℕ) : Prop where
  axis : D.axis=1
  r0 : D.Regular j
  r1 : D.Regular (j+1)
  s2 : D.Singular (j+2)
  r3 : D.Regular (j+3)
  s4 : D.Singular (j+4)
  s5 : D.Singular (j+5)
  r6 : D.Regular (j+6)
  r7 : D.Regular (j+7)

variable {D} {j : ℕ}

theorem Singular.zero (h : D.Singular j) (u : ℕ → Duo) :
    D.amplitude j u=0 ↔ u j false=0 := by
  rw [amplitude,div_eq_zero_iff]
  exact or_iff_left h.2

namespace PairWindow
variable (p : D.PairWindow j)
include p

theorem law {u w y} (hs : D.Strand u w y) :
    (D.relay j).holds (D.amplitude (j+2) u) (D.amplitude (j+4) u) :=
  hs.pair p.axis p.r0 p.r1 p.s2.1 p.r3 p.s4.1 p.r5 p.r6 p.s2.2 p.s4.2

theorem none (h : (D.relay j).det ≠ 0) : D.Observe (pairAt j) 0 := by
  refine ⟨[],by decide,?_⟩
  intro u w y hs _ i hi
  have he := mt (fun hn => (D.relay j).reduced hn (p.law hs)) h
  simp only [not_or,ne_eq,not_not,p.s2.zero,p.s4.zero] at he
  simp only [pairAt,List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl|rfl
  · exact he.1
  · exact he.2

theorem one (h : ¬(D.relay j).vanishes) : D.Observe (pairAt j) 1 := by
  by_cases hx : (D.relay j).ab=0 ∧ (D.relay j).bb=0
  · refine ⟨[j+4],le_rfl,?_⟩
    intro u w y hs hz i hi
    have hy := hz (j+4) (by simp)
    have ht := p.law hs
    rw [Residual.holds,(p.s4.zero u).mpr hy,zero_mul,add_zero,zero_mul,add_zero] at ht
    have he : D.amplitude (j+2) u = 0 := by
      by_contra hn
      exact h ⟨(mul_eq_zero.mp ht.1).resolve_left hn,hx.1,(mul_eq_zero.mp ht.2).resolve_left hn,hx.2⟩
    simp [pairAt] at hi
    rcases hi with rfl|rfl
    · exact (p.s2.zero u).mp he
    exact hy
  refine ⟨[j+2],le_rfl,?_⟩
  intro u w y hs hz i hi
  have hy := hz (j+2) (by simp)
  have ht := p.law hs
  rw [Residual.holds,(p.s2.zero u).mpr hy,zero_mul,zero_add,zero_mul,zero_add] at ht
  have he : D.amplitude (j+4) u = 0 := by
    by_contra hn
    exact hx ⟨(mul_eq_zero.mp ht.1).resolve_left hn,(mul_eq_zero.mp ht.2).resolve_left hn⟩
  simp [pairAt] at hi
  rcases hi with rfl|rfl
  · exact hy
  exact (p.s4.zero u).mp he

end PairWindow
end Hepta.Diagram

