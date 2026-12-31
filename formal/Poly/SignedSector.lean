module

public import Poly.SignedCyclo
public import Poly.SignedRadius

@[expose] public section

/-! The sector identity in §2 of `families/有符号分割.md`.
We use b = ζa in the parallelogram calculation. Replacing b by b-a
would give the same B by alternation. -/

noncomputable section
namespace Poly.Signed
open Hepta Complex Winding
open scoped ComplexConjugate

variable {Γ : AddSubgroup ℂ} {R : AddSubgroup Fn} {a b C : ℂ} {p q n : ℕ}

theorem B_ratio (hm : moves Γ n ≤ R) (hn : 0 < n) (hs : Stable n Γ)
    (hC : C ∈ coeff n) (hN : conj C*C = ((q*(p+q) : ℕ) : ℂ))
    (ha : a ∈ Γ) (hb : b ∈ Γ) :
    q • B R (C*a) (C*b) = (p+q) • B R (q • a) (q • b) := by
  have ht := moves_trans hm
  rw [B_transfer hm hn hs hC ha (hs.mul hC hb),← mul_assoc (conj C),hN,
    ← nsmul_eq_mul,B_nsmul_right ht ha hb,B_nsmul_left ht ha (Γ.nsmul_mem hb q),
    B_nsmul_right ht ha hb]
  simp only [← mul_nsmul]
  rw [Nat.mul_right_comm]

theorem sector_two (hm : moves Γ n ≤ R) (hn : 3 ≤ n) (he : Even n)
    (hs : Stable n Γ) (ha : a ∈ Γ) {s : ℂ} (hz : s ≠ 0) (h : (2:ℕ) • a = s) :
    piece R (W n s) = (2:ℕ) • B R a (root n*a) := by
  have hd : 0 < det (s-0) (root n*s-0) := by
    rw [sub_zero,sub_zero,det_sector]
    exact mul_pos (normSq_pos.mpr hz) (sec_root_im_pos hn)
  rw [W,← A_pos R hd,← h,← dilate_two hm (by omega) he ha (hs ha)]
  rw [two_smul,two_smul,mul_add]

/-- An integer equality of actual sector indicators, with an arbitrary
complex multiplier of the specified norm. -/
theorem sector_balance (hn : 3 ≤ n) (he : Even n) (hs : Stable n Γ) (hq : 0 < q)
    (hC : C ∈ coeff n) (hN : conj C*C = ((q*(p+q) : ℕ) : ℂ))
    (ha : a ∈ Γ) (hscale : 2*(q:ℂ)*a = 1) :
    q • piece (moves Γ n) (W n (C/(q:ℂ))) = (p+q) • piece (moves Γ n) (W n 1) := by
  have hq' : (q:ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  have hc : C ≠ 0 := by
    intro hc
    have hnz : ((q*(p+q) : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (show q*(p+q) ≠ 0 by positivity)
    exact hnz (by rw [← hN,hc,mul_zero])
  have h₁ : (2:ℕ) • (C*a) = C/(q:ℂ) := by
    rw [two_smul,eq_div_iff hq']
    linear_combination C * hscale
  have h₂ : (2:ℕ) • (q • a) = 1 := by
    rw [two_smul,nsmul_eq_mul]
    linear_combination hscale
  rw [sector_two le_rfl hn he hs (hs.mul hC ha) (div_ne_zero hc hq') h₁,
    sector_two le_rfl hn he hs (Γ.nsmul_mem ha q) one_ne_zero h₂,
    mul_left_comm (root n) C,show root n * (q • a) = q • (root n*a) by simp only [nsmul_eq_mul,mul_left_comm (root n) (q:ℂ)]]
  have hB := B_ratio (R := moves Γ n) le_rfl (by omega) hs hC hN ha (hs ha)
  rw [two_smul,two_smul,nsmul_add,nsmul_add,hB]

def radiusRatio (p q : ℕ) : ℝ := Real.sqrt (1 + (p:ℝ)/q)
def multiplier (p q : ℕ) : ℝ := Real.sqrt ((q:ℝ)*((p:ℝ)+q))
def small (q : ℕ) : ℂ := (2*(q:ℂ))⁻¹

theorem multiplier_norm (p q : ℕ) :
    conj (multiplier p q : ℂ)*(multiplier p q : ℂ) = ((q*(p+q) : ℕ) : ℂ) := by
  rw [conj_ofReal,← ofReal_mul,← sq,multiplier,Real.sq_sqrt (by positivity)]
  push_cast
  rfl

theorem radius_ge (p q : ℕ) : 1 ≤ radiusRatio p q := by
  rw [radiusRatio,Real.le_sqrt (by norm_num) (by positivity)]
  have : (0:ℝ) ≤ (p:ℝ)/q := by positivity
  linarith

theorem multiplier_ratio (p : ℕ) (hq : 0 < q) :
    (multiplier p q : ℂ)/(q:ℂ) = (radiusRatio p q : ℂ) := by
  have hq' : (0:ℝ) < q := by exact_mod_cast hq
  have he : multiplier p q / q = radiusRatio p q := by
    apply (sq_eq_sq₀ (by unfold multiplier; positivity) (by unfold radiusRatio; positivity)).mp
    rw [div_pow,multiplier,radiusRatio,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
    field_simp
    ring
  exact_mod_cast he

theorem small_scale (hq : 0 < q) : 2*(q:ℂ)*small q = 1 := by
  have hq' : (q:ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  exact mul_inv_cancel₀ (mul_ne_zero (by norm_num) hq')

theorem small_mem {d : ℂ} (hd : d ∈ coeff n) (hd' : d ≠ 0) (q : ℕ) :
    small q ∈ lattice n (2*(q:ℂ)*d)⁻¹ := by
  have he : (2*(q:ℂ)*d)⁻¹ * d = small q := by
    rw [mul_inv_rev,mul_comm d⁻¹,mul_assoc,inv_mul_cancel₀ hd',mul_one,small]
  rw [← he]
  exact lattice_mem hd _

theorem sector (hn : 3 ≤ n) (he : Even n) (hs : Stable n Γ) (hq : 0 < q)
    (hC : (multiplier p q : ℂ) ∈ coeff n) (ha : small q ∈ Γ) :
    q • piece (moves Γ n) (W n (radiusRatio p q)) =
      (p+q) • piece (moves Γ n) (W n 1) := by
  rw [← multiplier_ratio p hq]
  exact sector_balance hn he hs hq hC (multiplier_norm p q) ha (small_scale hq)

end Poly.Signed
