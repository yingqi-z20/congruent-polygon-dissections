module
public import Hepta.OffScale

@[expose] public section
noncomputable section
namespace Hepta.Offset
open Complex
open scoped ComplexConjugate

open Q42 Petal Arc
variable {ρ : ℂ}

inductive Cord where
  | seed (i a : ℕ)
  | roll (s : Step) (r : Cord)
  | tilt (k : ℤ) (r : Cord)
  | move (part : Part) (neg : Bool) (r : Cord)

namespace Cord

def valid : Cord → Prop
  | .seed _ a => good a
  | .roll _ r | .tilt _ r | .move _ _ r => r.valid

def val (ρ : ℂ) (t : Param4) (w : ℝ) : Cord → ℂ
  | .seed i a => Offset.seed ρ i a
  | .roll s r => s.act ρ (val ρ t w r)
  | .tilt k r => unit ρ w^k * val ρ t w r
  | .move part neg r => val ρ t w r + if neg then -amount part t ρ else amount part t ρ

def read (x : ℤ) : Cord → ℕ → ℤ → Form
  | .seed i a,n,j => first x j i a n
  | .roll s r,n,j => read x r (s.phase n) (if s.rev then -j else j)
  | .tilt k r,n,j => read x r n (j+k)
  | .move part neg r,n,j => (read x r n j).add
      (if neg then (plus x j part n).flip else plus x j part n)

def proj (ρ : ℂ) (t : Param4) (r : Cord) (n : ℕ) (j : ℤ) (w : ℝ) :=
  (Arc.dir ρ w n j * val ρ t w r).re

variable (h : Compass ρ)
include h

theorem read_ok {t : Param4} (ht : t.legal) (x : ℤ) (r : Cord)
    (hv : r.valid) (n : ℕ) (j : ℤ) :
    (r.read x n j).tracks t (r.proj ρ t n j (eval x) * H * 4096) := by
  unfold proj
  induction r generalizing n j with
  | seed i a => exact first_ok h t x j i a n hv
  | roll s r ih => rw [read,val,Rope.turn h];exact ih hv _ _
  | tilt k r ih => rw [read,val,Rope.skew h];exact ih hv _ _
  | move part neg r ih =>
    have he := plus_ok h ht x j part n
    rw [read,val,mul_add,add_re,add_mul,add_mul]
    cases neg
    · exact (ih hv n j).add he
    · simp only [ite_true,mul_neg,neg_re,neg_mul]
      exact (ih hv n j).add he.flip

end Cord
end Hepta.Offset


