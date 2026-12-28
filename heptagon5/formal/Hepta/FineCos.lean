module
public import Hepta.FineError

@[expose] public section
noncomputable section
namespace Hepta.Fine
open Complex
open scoped ComplexConjugate

open Q42

theorem accurate {n : ℕ} (hn : n<1260) : |(B:ℝ)*d n - raw n| ≤ err n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hl : n<2
    · interval_cases n
      · rw [d,pow_zero,one_re,show raw 0=2*B by decide +kernel,show err 0=0 by decide]
        push_cast
        rw [mul_one,mul_comm,sub_self,abs_zero]
      · rw [d,pow_one,show raw 1=base by decide +kernel,show err 1=1 by decide,Int.cast_one]
        exact isolate
    have hc := (checked ⟨n,hn⟩).2.2.resolve_left hl
    exact err_step (i:=n/2) (j:=n-n/2) (by omega) (by omega) (by omega) hc
      (ih _ (by omega) (by omega)) (ih _ (by omega) (by omega)) (ih _ (by omega) (by omega))

theorem estimate_small {n : ℕ} (hn : n<1260) :
    |(ζ^n).re * (H:ℝ) - cosine n| ≤ 1 := by
  have hf : |(H:ℝ)*raw n-2*B*(cosine n:ℝ)|+(H:ℝ)*err n ≤ 2*(B:ℝ) := by
    exact_mod_cast (checked ⟨n,hn⟩).2.1
  have ha := accurate hn
  rw [d,abs_le] at ha
  have hp : 0<(H:ℝ) := by norm_num [H]
  rw [abs_le]
  constructor
  · apply le_of_mul_le_mul_left _ (show (0:ℝ)<2*B by have := Bpos;positivity)
    linarith only [hf,mul_le_mul_of_nonneg_left ha.1 hp.le,neg_le_abs
      ((H:ℝ)*raw n-2*B*(cosine n:ℝ))]
  apply le_of_mul_le_mul_left _ (show (0:ℝ)<2*B by have := Bpos;positivity)
  linarith only [hf,mul_le_mul_of_nonneg_left ha.2 hp.le,le_abs_self
    ((H:ℝ)*raw n-2*B*(cosine n:ℝ))]

theorem estimate (n : ℕ) : |(ζ^n).re * (H:ℝ) - cosine (n%1260)| ≤ 1 := by
  have he := estimate_small (Nat.mod_lt n (by decide : 0<1260))
  rwa [pow_mod_eq prim.pow_eq_one] at he

end Hepta.Fine
