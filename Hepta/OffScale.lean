module
public import Hepta.OffSample

@[expose] public section
noncomputable section
namespace Hepta.Offset
open Complex
open scoped ComplexConjugate

open Q42 Petal Arc
variable {ρ : ℂ}


def first (x j : ℤ) (i a n : ℕ) : Form :=
  ⟨A0 a*project x j (n+6*i)+A1 a*project x j (n+(6*i+6)),0,0,0,0,16384⟩

inductive Part where
  | c | p | e

def amount (b : Part) (t : Param4) (ρ : ℂ) : ℂ :=
  match b with
  | .c => t.c
  | .p => t.toParam.p ρ
  | .e => t.e

def plus (x j : ℤ) (b : Part) (n : ℕ) : Form :=
  match b with
  | .c => ⟨0,4096*project x j n,0,0,0,98304⟩
  | .p => ⟨0,0,4096*project x j n,4096*(project x j (n+7)-project x j (n+35)),0,196608⟩
  | .e => ⟨0,0,0,0,4096*project x j n,262144⟩

def level : Form := ⟨4096*C 3,0,0,0,0,16384⟩

variable (h : Compass ρ)
include h

theorem level_ok (t : Param4) : level.tracks t ((ρ^3).re*H*4096) := by
  have he := h.estimate 3
  simp only [level,Form.tracks,Form.val,Int.cast_mul,Int.cast_ofNat,Int.cast_zero,
    zero_mul,add_zero]
  rw [abs_le] at he ⊢
  constructor <;> linarith only [he.1,he.2]

theorem first_ok (t : Param4) (x j : ℤ) (i a n : ℕ) (ha : good a) :
    (first x j i a n).tracks t ((Arc.dir ρ (eval x) n j * seed ρ i a).re * H * 4096) := by
  obtain ⟨h₀,h₁,h₂⟩ := factors ha
  have h₀' : 0≤(A0 a:ℝ) := by exact_mod_cast h₀
  have h₁' : 0≤(A1 a:ℝ) := by exact_mod_cast h₁
  have h₂' : (A0 a:ℝ)+A1 a ≤4096 := by exact_mod_cast h₂
  have hm := addAbs
    (mulAbs (abs_of_nonneg h₀').le (project_ok h x j (n+6*i)))
    (mulAbs (abs_of_nonneg h₁').le (project_ok h x j (n+(6*i+6))))
  have he : Arc.dir ρ (eval x) n j * seed ρ i a =
      ((1/4096:ℝ):ℂ)*(((A0 a:ℝ):ℂ)*Arc.dir ρ (eval x) (n+6*i) j +
        ((A1 a:ℝ):ℂ)*Arc.dir ρ (eval x) (n+(6*i+6)) j) := by
    rw [← dir_add ρ (eval x) n (6*i),← dir_add ρ (eval x) n (6*i+6),seed]
    push_cast
    ring
  rw [he]
  simp only [Form.tracks,first,Form.val,add_re,mul_re,ofReal_re,ofReal_im,
    zero_mul,sub_zero,Int.cast_zero,add_zero]
  push_cast
  unfold Arc.dir
  rw [abs_le] at hm ⊢
  constructor <;> linarith only [hm.1,hm.2,h₂']

theorem plus_ok {t : Param4} (ht : t.legal) (x j : ℤ) (b : Part) (n : ℕ) :
    (plus x j b n).tracks t ((Arc.dir ρ (eval x) n j * amount b t ρ).re * H * 4096) := by
  have ht₁ := mulAbs ht.1.1 (project_ok h x j n)
  have ht₂ := mulAbs ht.1.2.1 (project_ok h x j n)
  have ht₃ := mulAbs ht.1.2.2 (subAbs (project_ok h x j (n+7)) (project_ok h x j (n+35)))
  have ht₄ := mulAbs ht.2 (project_ok h x j n)
  have hm := addAbs ht₂ ht₃
  cases b <;>
    simp only [Form.tracks,plus,amount,Form.val,Param.p,Int.cast_zero,zero_add,
      zero_mul,add_zero,mul_add,mul_left_comm (Arc.dir ρ (eval x) n j) (t.y:ℂ),mul_sub,dir_add,
      add_re,sub_re,mul_re,ofReal_re,ofReal_im,mul_zero,sub_zero] <;>
    push_cast <;> unfold Arc.dir <;> rw [abs_le] <;>
    constructor <;> linarith only [(abs_le.mp ht₁).1,(abs_le.mp ht₁).2,
      (abs_le.mp hm).1,(abs_le.mp hm).2,(abs_le.mp ht₄).1,(abs_le.mp ht₄).2]

end Hepta.Offset
