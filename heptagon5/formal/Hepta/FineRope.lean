module
public import Hepta.FinePoint

@[expose] public section
noncomputable section
namespace Hepta.Fine
open Complex
open scoped ComplexConjugate

open Q42

open Petal Arc

def phase (f : Step) (a : ℕ) := (if f.rev then 1259*(a+f.angle) else a+f.angle) % 1260

theorem backwards (j : ℕ) : ζ^(1259*j) = conj (ζ^j) := by
  have hi : ζ^1259=conj ζ := by
    apply mul_right_cancel₀ (prim.ne_zero (by decide))
    rw [← pow_succ,mul_comm (conj ζ),mul_conj',prim.norm'_eq_one (by decide),prim.pow_eq_one]
    norm_num
  rw [pow_mul,hi,map_pow]

theorem fineTwist (b : Bool) (j : ℕ) :
    ζ^(if b then 1259*j else j)=swapConj b (ζ^j) := by
  cases b <;> simp [backwards]

inductive Rope where
  | seed (i a : ℕ)
  | roll (s : Step) (r : Rope)
  | tilt (k : ℤ) (r : Rope)
  | move (part neg : Bool) (r : Rope)

namespace Rope

def valid : Rope → Prop
  | .seed _ a => a ≤ 16
  | .roll _ r | .tilt _ r | .move _ _ r => r.valid

def val (t : Param) (w : ℝ) : Rope → ℂ
  | .seed i a => Plane.seed ρ i a
  | .roll s r => s.act ζ (val t w r)
  | .tilt k r => unit ρ w^k * val t w r
  | .move part neg r => val t w r + if neg then -addend part t ρ else addend part t ρ

def read (x : ℤ) : Rope → ℕ → ℤ → Petal.Plane
  | .seed i a,n,j => start x j i a n
  | .roll s r,n,j => read x r (phase s n) (if s.rev then -j else j)
  | .tilt k r,n,j => read x r n (j+k)
  | .move part neg r,n,j => (read x r n j).add
      (if neg then (shift x j part n).flip else shift x j part n)

def proj (t : Param) (r : Rope) (n : ℕ) (j : ℤ) (w : ℝ) :=
  (dir w n j * val t w r).re



theorem turn (w : ℝ) (s : Step) (n : ℕ) (j : ℤ) (z : ℂ) :
    (dir w n j * s.act ζ z).re =
      (dir w (phase s n) (if s.rev then -j else j) * z).re := by
  have he : unit ρ w^(-j) = conj (unit ρ w^j) := by
    rw [zpow_neg,inv_eq_conj (by rw [norm_zpow,unit_one main,one_zpow])]
  rw [dir,dir,Step.act,phase,pow_mod_eq prim.pow_eq_one,fineTwist,pow_add]
  rcases s with ⟨_|_,i⟩
  · simp only [swapConj_false,Bool.false_eq_true,ite_false,mul_assoc];rw [mul_left_comm (unit ρ w^j)]
  · simp only [swapConj_true,ite_true,he]
    rw [← map_mul,← conj_conj z,← map_mul,conj_re,conj_conj]
    congr 1
    ring

theorem skew (w : ℝ) (n : ℕ) (j k : ℤ) (z : ℂ) :
    dir w n j * (unit ρ w^k * z) = dir w n (j+k)*z := by
  rw [dir,dir,zpow_add₀ (unit_ne main w),mul_assoc,mul_assoc,mul_assoc]

theorem read_ok {t : Param} (ht : t.bounded) (x : ℤ) (r : Rope)
    (hv : r.valid) (n : ℕ) (j : ℤ) :
    (r.read x n j).tracks t (r.proj t n j (eval x) * H * 16) := by
  unfold proj
  induction r generalizing n j with
  | seed i a => exact begin_ok t x j i a n hv
  | roll s r ih => rw [read,val,turn];exact ih hv _ _
  | tilt k r ih => rw [read,val,skew];exact ih hv _ _
  | move part neg r ih =>
    have he := shift_ok ht x j part n
    rw [read,val,mul_add,add_re,add_mul,add_mul]
    cases neg
    · exact (ih hv n j).add he
    · simp only [ite_true,mul_neg,neg_re,neg_mul]
      exact (ih hv n j).add he.flip

end Rope
end Hepta.Fine


