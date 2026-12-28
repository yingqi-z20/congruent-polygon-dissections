module
public import Hepta.ArcPoint

@[expose] public section
noncomputable section
namespace Hepta.Arc
open Complex
open scoped ComplexConjugate

open Q42 Petal
variable {ρ : ℂ}


-- The origin in the orbit tree is c.  Each displacement is either c or p.
inductive Rope where
  | seed (i a : ℕ)
  | roll (s : Step) (r : Rope)
  | tilt (k : ℤ) (r : Rope)
  | move (part neg : Bool) (r : Rope)

namespace Rope

def valid : Rope → Prop
  | .seed _ a => a ≤ 16
  | .roll _ r | .tilt _ r | .move _ _ r => r.valid

def val (ρ : ℂ) (t : Param) (w : ℝ) : Rope → ℂ
  | .seed i a => Plane.seed ρ i a
  | .roll s r => s.act ρ (val ρ t w r)
  | .tilt k r => unit ρ w^k * val ρ t w r
  | .move part neg r => val ρ t w r + if neg then -addend part t ρ else addend part t ρ

def read (x : ℤ) : Rope → ℕ → ℤ → Petal.Plane
  | .seed i a,n,j => start x j i a n
  | .roll s r,n,j => read x r (s.phase n) (if s.rev then -j else j)
  | .tilt k r,n,j => read x r n (j+k)
  | .move part neg r,n,j => (read x r n j).add
      (if neg then (shift x j part n).flip else shift x j part n)

def proj (ρ : ℂ) (t : Param) (r : Rope) (n : ℕ) (j : ℤ) (w : ℝ) :=
  (dir ρ w n j * val ρ t w r).re

variable (h : Compass ρ)
include h

theorem turn (w : ℝ) (s : Step) (n : ℕ) (j : ℤ) (z : ℂ) :
    (dir ρ w n j * s.act ρ z).re =
      (dir ρ w (s.phase n) (if s.rev then -j else j) * z).re := by
  have he : unit ρ w^(-j) = conj (unit ρ w^j) := by
    rw [zpow_neg,inv_eq_conj (by rw [norm_zpow,unit_one h,one_zpow])]
  rw [dir,dir,Step.act,Step.phase,pow_mod_eq h.prim.pow_eq_one,h.twist_act,pow_add]
  rcases s with ⟨_|_,i⟩
  · simp only [swapConj_false,Bool.false_eq_true,ite_false,mul_assoc];rw [mul_left_comm (unit ρ w^j)]
  · simp only [swapConj_true,ite_true,he]
    rw [← map_mul,← conj_conj z,← map_mul,conj_re,conj_conj]
    congr 1
    ring

theorem skew (w : ℝ) (n : ℕ) (j k : ℤ) (z : ℂ) :
    dir ρ w n j * (unit ρ w^k * z) = dir ρ w n (j+k)*z := by
  rw [dir,dir,zpow_add₀ (unit_ne h w),mul_assoc,mul_assoc,mul_assoc]

theorem read_ok {t : Param} (ht : t.bounded) (x : ℤ) (r : Rope)
    (hv : r.valid) (n : ℕ) (j : ℤ) :
    (r.read x n j).tracks t (r.proj ρ t n j (eval x) * H * 16) := by
  unfold proj
  induction r generalizing n j with
  | seed i a => exact begin_ok h t x j i a n hv
  | roll s r ih => rw [read,val,turn h];exact ih hv _ _
  | tilt k r ih => rw [read,val,skew h];exact ih hv _ _
  | move part neg r ih =>
    have he := shift_ok h ht x j part n
    rw [read,val,mul_add,add_re,add_mul,add_mul]
    cases neg
    · exact (ih hv n j).add he
    · simp only [ite_true,mul_neg,neg_re,neg_mul]
      exact (ih hv n j).add he.flip

end Rope
end Hepta.Arc

