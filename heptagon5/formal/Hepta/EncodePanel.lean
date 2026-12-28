module
public import Hepta.Consequence
public import Hepta.Central42
public import Hepta.EdgeCross

@[expose] public section
namespace Hepta.Pack
open Complex Q42 Jet
open scoped ComplexConjugate


noncomputable def shifts (L : Layout 7) : Fin 6 → ℂ :=
  ![L.f 2 0,conj (L.f 2 0),L.f 3 0,conj (L.f 3 0),L.f 4 0,conj (L.f 4 0)]

def shift (i : Fin 5) (b : Bool) : Term :=
  if b then ![0,0,.var 1,.var 3,.var 5] i else ![0,0,.var 0,.var 2,.var 4] i

def amp (w : Run) (j p q : ℕ) (r b : Bool) : Term :=
  let f := fun i : Fin 5 =>
    if (w.atIndex i).rev = r then
      (.root (twist b ((w.atIndex i).angle*j)):Term) *
        (shift i b).exp p * (shift i (!b)).exp q
    else 0
  f 0 + (f 1 + (f 2 + (f 3 + f 4)))

theorem amp_ev (z : ℂ) (x : Fin 6 → ℂ) (w : Run) (j p q : ℕ) (r b : Bool) :
    (amp w j p q r b).ev z x =
      ∑ i : Fin 5, if (w.atIndex i).rev = r then
        z^(twist b ((w.atIndex i).angle*j)) *
        ((shift i b).ev z x)^p * ((shift i (!b)).ev z x)^q else 0 := by
  simp [amp,Fin.sum_univ_succ,apply_ite (Term.ev z x)]

theorem invert_pow {z : ℂ} (hz : IsPrimitiveRoot z 42) (n : ℕ) :
    z^(41*n)=conj (z^n) := by
  rw [pow_mul,map_pow]
  congr 1
  rw [← Complex.inv_eq_conj (hz.norm'_eq_one (by decide))]
  apply mul_right_cancel₀ (hz.ne_zero (by decide))
  rw [← pow_succ,hz.pow_eq_one,inv_mul_cancel₀ (hz.ne_zero (by decide))]

namespace Read
variable {L : Layout 7} {z : ℂ} {w : Run} (h : Pose L z w)
include h

theorem shift_ev (i : Fin 5) (b : Bool) :
    (shift i b).ev z (shifts L) = swapConj b (L.f i 0) := by
  fin_cases i <;> cases b <;> simp [shift,shifts,h.zero,h.one]

theorem projection (j p q : ℕ) (r b : Bool) :
    (amp w j p q r b).ev z (shifts L) =
      swapConj b (h.diag.panelSum j p q r) := by
  rw [amp_ev,Diagram.panelSum]
  simp only [shift_ev h,h.xy_coeff,h.trans]
  change (∑ i : Fin 5, if (w.atIndex i).rev = r then _ else (0:ℂ)) =
    swapConj b (∑ i : Fin 5, if (w.atIndex i).rev = r then _ else (0:ℂ))
  cases b
  · simp [twist,pow_mul]
  · simp only [swapConj_true,map_sum]
    apply Finset.sum_congr rfl
    intro i _
    split
    · simp only [twist,↓reduceIte,invert_pow h.prim,pow_mul,map_mul,map_pow,conj_conj]
      rfl
    · rw [map_zero]

theorem block (j : ℕ) (r b : Bool) (x : Fin 6 → ℂ) :
    (amp w j 0 0 r b).ev z x = swapConj b (h.diag.panelSum j 0 0 r) := by
  rw [← projection h]
  simp only [amp_ev,pow_zero,mul_one]

end Read

abbrev V := Bool → Term
def pair (a b : Term) : V := fun c => if c then b else a
noncomputable def readV (z : ℂ) (x : Fin 6 → ℂ) (v : V) : Duo := fun b => Term.ev z x (v b)
def mult (s : Term) (v : V) : V := fun b => s * v b

def applyP (w : Run) (j p q : ℕ) (v : V) : V :=
  pair (amp w j p q false false * v false + amp w j p q true false * v true)
       (amp w j p q true true * v false + amp w j p q false true * v true)

def right (w : Run) (j : ℕ) : V :=
  pair (amp w j 0 0 true false) (-amp w j 0 0 false false)
def left (w : Run) (j : ℕ) (v : V) : Term :=
  amp w j 0 0 false true * v false - amp w j 0 0 true false * v true
def adj (w : Run) (j : ℕ) (v : V) : V :=
  pair (left w j v) (-amp w j 0 0 true true * v false + amp w j 0 0 false false * v true)
def det (w : Run) (j : ℕ) : Term :=
  amp w j 0 0 false false * amp w j 0 0 false true -
  amp w j 0 0 true false * amp w j 0 0 true true

end Hepta.Pack

