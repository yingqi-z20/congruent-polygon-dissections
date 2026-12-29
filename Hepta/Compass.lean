module
public import Hepta.CosTable

@[expose] public section
noncomputable section
namespace Hepta.Q42
open Complex
open scoped ComplexConjugate


theorem bigpos : (0:ℝ) < big := by norm_num [big]
theorem Hpos : (0:ℝ) < H := by norm_num [H]

theorem addAbs {a b c d : ℝ} (ha : |a| ≤ c) (hb : |b| ≤ d) :
    |a+b| ≤ c+d := (abs_add_le a b).trans (add_le_add ha hb)

theorem subAbs {a b c d : ℝ} (ha : |a| ≤ c) (hb : |b| ≤ d) :
    |a-b| ≤ c+d := by simpa [sub_eq_add_neg] using addAbs ha (show |-b| ≤ d by rwa [abs_neg])

theorem mulAbs {a b c d : ℝ} (ha : |a| ≤ c) (hb : |b| ≤ d) :
    |a*b| ≤ c*d := by rw [abs_mul]; exact mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg _).trans ha)

namespace Compass
variable {ρ : ℂ} (h : Compass ρ)
include h

theorem err (n : ℕ) (hn : n < 42) :
    |(big:ℝ)*(2*(ρ^n).re) - guess n| ≤ 4^n := by
  induction n using Nat.twoStepInduction with
  | zero => norm_num [guess,big]
  | one => simpa [guess,double] using h.range.trans (by norm_num : (1:ℝ) ≤ 4)
  | more i hi hj =>
    let V := fun j : ℕ => 2*(ρ^j).re
    let E := fun j : ℕ => (big:ℝ)*V j - guess j
    have hB : |(big:ℝ)| ≤ big := (abs_of_pos bigpos).le
    have hd : |(double:ℝ)| ≤ 2*(big:ℝ) := by norm_num [big,double]
    have ha : |(guess (i+2):ℝ)*big - guess (i+1)*(double:ℝ) + guess i*(big:ℝ)| ≤ big := by
      exact_mod_cast table1 ⟨i,by omega⟩
    have h₁ : |E i| ≤ 4^i := hi (by omega)
    have h₂ : |E (i+1)| ≤ 4^(i+1) := hj (by omega)
    have h₃ := subAbs (addAbs (subAbs (mulAbs hd h₂) (mulAbs hB h₁))
      (mulAbs h.range (mulAbs hB (h.bound (i+1))))) ha
    have he : (big:ℝ) * E (i+2) = double * E (i+1) - big * E i +
        ((big:ℝ)*(2*ρ.re)-double)*(big*(2*(ρ^(i+1)).re)) -
        ((guess (i+2):ℝ)*big - guess (i+1)*(double:ℝ) + guess i*(big:ℝ)) := by
      unfold E V
      rw [h.recurrence]
      ring
    rw [← he,abs_mul, abs_of_pos bigpos] at h₃
    change |E (i+2)| ≤ _
    apply le_of_mul_le_mul_left _ bigpos
    apply h₃.trans
    have ht := one_le_pow₀ (show 1 ≤ (4:ℝ) by norm_num) (n:=i)
    rw [pow_add _ i 2,pow_succ _ i]
    nlinarith [mul_le_mul_of_nonneg_left ht bigpos.le,bigpos]

theorem estimate (n : ℕ) : |(ρ^n).re * H - C (n % 42)| ≤ 1 := by
  let i := n%42
  have hi : i < 42 := Nat.mod_lt _ (by decide)
  have h₁ : |(guess i:ℝ)*H - 2*big*(C i:ℝ)| + H*4^i ≤ 2*(big:ℝ) := by
    exact_mod_cast table2 ⟨i,hi⟩
  have h₂ := addAbs (mulAbs (h.err i hi) ((abs_of_pos Hpos).le))
    (show |(guess i:ℝ)*H - 2*big*(C i:ℝ)| ≤ |(guess i:ℝ)*H - 2*big*(C i:ℝ)| from le_rfl)
  rw [show ((big:ℝ)*(2*(ρ^i).re) - guess i)*H + ((guess i:ℝ)*H-2*big*(C i:ℝ)) =
      (2*(big:ℝ))*((ρ^i).re*H-C i) by ring,abs_mul,abs_of_pos (by linarith [bigpos] : 0 < 2*(big:ℝ)),
      show ρ^i = ρ^n from pow_mod_eq h.prim.pow_eq_one _] at h₂
  apply le_of_mul_le_mul_left _ (show 0 < 2*(big:ℝ) by linarith [bigpos])
  change 2*(big:ℝ)*|(ρ^n).re*H-C i| ≤ _
  linarith

end Compass

def reps : List ℕ := [1,5,11,13,17,19]

theorem locate {z : ℂ} (hz : IsPrimitiveRoot z 42) :
    ∃ u ∈ reps, ∃ ρ, Compass ρ ∧ z = ρ^u := by
  have h := root_primitive (n := 42) (by decide)
  obtain ⟨j,hj,rfl⟩ := h.eq_pow_of_pow_eq_one hz.pow_eq_one
  have ht : ∀ j : Fin 42, j.val.Coprime 42 → j.val ∈ reps ∨ 42 - j.val ∈ reps := by
    decide +kernel
  rcases ht ⟨j,hj⟩ ((h.pow_iff_coprime (by decide) j).mp hz) with h₁|h₁
  · exact ⟨_, h₁, _, ⟨h, isolating⟩, rfl⟩
  · refine ⟨42-j,h₁,(root 42)⁻¹,⟨h.inv,?_⟩,?_⟩
    · rw [inv_eq_conj (h.norm'_eq_one (by decide)),conj_re]
      exact isolating
    · rw [inv_pow]
      apply mul_right_cancel₀ (pow_ne_zero (42-j) (h.ne_zero (by decide)))
      rw [← pow_add,Nat.add_sub_of_le hj.le,h.pow_eq_one,inv_mul_cancel₀ (pow_ne_zero _ (h.ne_zero (by decide)))]

end Hepta.Q42

