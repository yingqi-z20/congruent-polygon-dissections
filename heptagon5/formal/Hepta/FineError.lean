module
public import Hepta.FineTable

@[expose] public section
noncomputable section
namespace Hepta.Fine
open Complex
open scoped ComplexConjugate

open Q42

def d (n : ℕ) : ℝ := 2*(ζ^n).re

theorem dmax (k : ℕ) : |d k|≤2 := by
  rw [d,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  linarith [(abs_re_le_norm _).trans_eq (un k)]

theorem recurrence {i j : ℕ} (h : i≤j) : d i*d j = d (i+j)+d (j-i) := by
  have hu : conj (ζ^i)*ζ^i=1 := by rw [mul_comm,mul_conj',un];norm_num
  have ht : (ζ^i+conj (ζ^i))*ζ^j=ζ^(i+j)+ζ^(j-i) := by
    rw [add_mul,← pow_add]
    congr 1
    conv_lhs => rhs; rw [← Nat.add_sub_of_le h,pow_add]
    rw [← mul_assoc,hu,one_mul]
  have := congrArg Complex.re ht
  simp only [add_re,mul_re,conj_re,add_im,conj_im] at this
  unfold d
  linarith

theorem rmax {n : ℕ} (hn : n<1260) : |(raw n:ℝ)| ≤ 3*B := by
  exact_mod_cast (checked ⟨n,hn⟩).1

theorem err_step {i j n : ℕ} (h : i≤j) (hn : n=i+j)
    (hi : i<1260)
    (hf : |raw i*raw j - B*(raw n+raw (j-i))| +
      B*(3*err j + 2*err i + err (j-i)) ≤ B*err n)
    (h₁ : |(B:ℝ)*d i - raw i| ≤ err i)
    (h₂ : |(B:ℝ)*d j - raw j| ≤ err j)
    (h₃ : |(B:ℝ)*d (j-i) - raw (j-i)| ≤ err (j-i)) :
    |(B:ℝ)*d n - raw n| ≤ err n := by
  have hc : |(raw i:ℝ)*raw j - B*(raw n+raw (j-i):ℝ)| +
      B*(3*err j + 2*err i + err (j-i):ℝ) ≤ (B:ℝ)*err n := by exact_mod_cast hf
  have h₄ := mul_le_mul h₁ (dmax j) (abs_nonneg _) ((abs_nonneg _).trans h₁)
  have h₅ := mul_le_mul h₂ (rmax hi) (abs_nonneg _) ((abs_nonneg _).trans h₂)
  rw [← abs_mul,abs_le] at h₄ h₅
  rw [abs_le] at h₃ ⊢
  have he := congrArg (fun x : ℝ => (B:ℝ)^2*x) (recurrence h)
  simp only [← hn] at he
  have hp := Bpos
  constructor
  · apply le_of_mul_le_mul_left _ hp
    linarith only [he,h₅.1,mul_le_mul_of_nonneg_left h₄.1 hp.le,
      mul_le_mul_of_nonneg_left h₃.2 hp.le,hc,neg_le_abs ((raw i:ℝ)*raw j - B*(raw n+raw (j-i):ℝ))]
  apply le_of_mul_le_mul_left _ hp
  linarith only [he,h₅.2,mul_le_mul_of_nonneg_left h₄.2 hp.le,
    mul_le_mul_of_nonneg_left h₃.1 hp.le,hc,le_abs_self ((raw i:ℝ)*raw j - B*(raw n+raw (j-i):ℝ))]

end Hepta.Fine
