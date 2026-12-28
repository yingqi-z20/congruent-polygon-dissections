module
public import Hepta.HighRoot

@[expose] public section
namespace Hepta.High
open Complex
open scoped ComplexConjugate


def modulus (N : ℕ) := (phi (N:ℤ)).toNat
abbrev Res (N : ℕ) := ZMod (modulus N)

theorem lower {N : ℕ} (h : 2 ≤ N) : (N:ℤ)^12 ≤ phi (N:ℤ) := by
  have he (j : ℕ) : 2*(N:ℤ)^j ≤ N^(j+1) := by
    rw [pow_succ']
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast h) (by positivity)
  unfold phi
  have ha := he 10
  have hb := he 9
  have hc := he 8
  have hd := he 5
  have hf := he 4
  have hg := he 3
  norm_num at ha hb hc hd hf hg
  linarith [show (0:ℤ) ≤ N by positivity,show 0 ≤ (N:ℤ)^3 by positivity,show 0 ≤ (N:ℤ)^8 by positivity]

theorem modulus_eq {N : ℕ} (h : 2 ≤ N) : (modulus N:ℤ) = phi (N:ℤ) :=
  Int.toNat_of_nonneg ((show (0:ℤ) ≤ (N:ℤ)^12 by positivity).trans (lower h))

theorem phi_res {N : ℕ} (h : 2 ≤ N) : phi (N : Res N) = 0 := by
  have hh : ((phi (N:ℤ) : ℤ) : Res N) = 0 := by
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (by rw [modulus_eq h])
  simpa [phi] using hh

theorem small_zero {a N : ℤ} (h : N ∣ a) (ha : |a| < N) : a=0 := by
  apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs h
  have ht := ha.trans_le (le_abs_self N)
  exact_mod_cast (show (a.natAbs:ℤ) < N.natAbs by simpa using ht)

theorem unpack {N : ℤ} (hn : 0 < N) {d : ℕ} (v : Fin d → ℤ) (h : ∀ i, |v i| < N)
    (he : ∑ i, v i*N^i.val = 0) : ∀ i, v i = 0 := by
  induction d with
  | zero => exact fun i => Fin.elim0 i
  | succ d ih =>
    rw [Fin.sum_univ_succ] at he
    simp only [Fin.val_zero,Fin.val_succ,pow_zero,mul_one,pow_succ,← mul_assoc,← Finset.sum_mul] at he
    have h₀ : v 0=0 := by
      apply small_zero _ (h 0)
      refine ⟨-(∑ i : Fin d, v i.succ*N^i.val),?_⟩
      linarith
    rw [h₀,zero_add] at he
    intro i
    refine Fin.cases h₀ ?_ i
    exact ih (fun j => v j.succ) (fun j => h j.succ) ((mul_eq_zero.mp he).resolve_right hn.ne')

theorem exact_eval {N w : ℕ} (h : 2 ≤ N) (hw : 12*w < N) (v : Vec)
    (hv : ∀ i, |v i| ≤ (w:ℤ)) (hr : ev (N : Res N) v = 0) : ∀ i, v i=0 := by
  have hn : 2 ≤ (N:ℤ) := by exact_mod_cast h
  have hh : ((ev (N:ℤ) v:ℤ) : Res N) = 0 := by simpa [ev] using hr
  have he : ev (N:ℤ) v = 0 := by
    apply small_zero ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hh)
    rw [modulus_eq h]
    apply lt_of_lt_of_le _ (lower h)
    apply lt_of_le_of_lt (Finset.abs_sum_le_sum_abs _ _)
    have ht : ∀ i : Fin 12, |v i*(N:ℤ)^i.val| ≤ w*(N:ℤ)^11 := by
      intro i
      rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ (N:ℤ)^i.val)]
      exact mul_le_mul (hv _) (pow_le_pow_right₀ (by linarith : 1 ≤ (N:ℤ)) (by omega))
        (by positivity) (by positivity)
    apply lt_of_le_of_lt (Finset.sum_le_sum fun i _ => ht i)
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_assoc,pow_succ' _ 11]
    exact mul_lt_mul_of_pos_right (by exact_mod_cast hw) (by positivity)
  apply unpack (by linarith : (0:ℤ) < N) v _ he
  exact fun i => (hv i).trans_lt (by exact_mod_cast (show w < N by omega))

end Hepta.High

