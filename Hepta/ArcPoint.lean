module
public import Hepta.ArcRound

@[expose] public section
noncomputable section
namespace Hepta.Arc
open Complex
open scoped ComplexConjugate

open Q42 Petal
variable {ρ : ℂ}


def start (x j : ℤ) (i a n : ℕ) : Petal.Plane :=
  ⟨(16-(a:ℤ))*project x j (n+6*i)+a*project x j (n+(6*i+6)),0,0,0,64⟩

def addend (b : Bool) (t : Param) (ρ : ℂ) : ℂ :=
  if b then t.p ρ else (t.c:ℂ)

def shift (x j : ℤ) (b : Bool) (n : ℕ) : Petal.Plane :=
  if b then ⟨0,0,16*project x j n,16*(project x j (n+7)-project x j (n+35)),768⟩
  else ⟨0,16*project x j n,0,0,384⟩

def dir (ρ : ℂ) (w : ℝ) (n : ℕ) (j : ℤ) := ρ^n*unit ρ w^j

theorem dir_add (ρ : ℂ) (w : ℝ) (n k : ℕ) (j : ℤ) :
    dir ρ w n j * ρ^k = dir ρ w (n+k) j := by
  rw [dir,dir,pow_add,mul_right_comm]

variable (h : Compass ρ)
include h

theorem begin_ok (t : Param) (x j : ℤ) (i a n : ℕ) (ha : a ≤ 16) :
    (start x j i a n).tracks t ((dir ρ (eval x) n j * Plane.seed ρ i a).re * H * 16) := by
  have ha' : (a:ℝ) ≤ 16 := by exact_mod_cast ha
  have hm := addAbs
    (mulAbs (abs_of_nonneg (sub_nonneg.mpr ha')).le (project_ok h x j (n+6*i)))
    (mulAbs (abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) a)).le (project_ok h x j (n+(6*i+6))))
  have he : dir ρ (eval x) n j * Plane.seed ρ i a =
      ((1/16:ℝ):ℂ)*(((16-(a:ℝ):ℝ):ℂ)*dir ρ (eval x) (n+6*i) j +
        ((a:ℝ):ℂ)*dir ρ (eval x) (n+(6*i+6)) j) := by
    rw [← dir_add ρ (eval x) n (6*i),← dir_add ρ (eval x) n (6*i+6),Plane.seed,Track.pos]
    push_cast
    ring
  rw [he]
  simp only [Plane.tracks,start,Plane.val,add_re,mul_re,ofReal_re,ofReal_im,
    zero_mul,sub_zero,Int.cast_zero,add_zero]
  push_cast
  unfold dir
  rw [abs_le] at hm ⊢
  constructor <;> linarith only [hm.1,hm.2]

theorem shift_ok {t : Param} (ht : t.bounded) (x j : ℤ) (b : Bool) (n : ℕ) :
    (shift x j b n).tracks t ((dir ρ (eval x) n j * addend b t ρ).re * H * 16) := by
  have ht₁ := mulAbs ht.1 (project_ok h x j n)
  have ht₂ := mulAbs ht.2.1 (project_ok h x j n)
  have ht₃ := mulAbs ht.2.2 (subAbs (project_ok h x j (n+7)) (project_ok h x j (n+35)))
  cases b
  · simp only [Plane.tracks,shift,addend,Plane.val,Bool.false_eq_true,ite_false,
      Int.cast_zero,zero_add,zero_mul,add_zero,mul_re,ofReal_re,ofReal_im,mul_zero,sub_zero]
    push_cast
    unfold dir
    rw [abs_le] at ht₁ ⊢
    constructor <;> linarith only [ht₁.1,ht₁.2]
  · have hm := addAbs ht₂ ht₃
    simp only [Plane.tracks,shift,addend,Plane.val,Param.p,ite_true,Int.cast_zero,zero_add,
      zero_mul,mul_add,mul_left_comm (dir ρ (eval x) n j) (t.y:ℂ),mul_sub,dir_add,
      add_re,sub_re,mul_re,ofReal_re,ofReal_im,mul_zero,zero_mul,sub_zero]
    push_cast
    unfold dir
    rw [abs_le] at hm ⊢
    constructor <;> linarith only [hm.1,hm.2]

end Hepta.Arc

