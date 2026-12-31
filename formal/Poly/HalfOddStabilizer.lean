module

public import Poly.HalfOddOrbit

@[expose] public section

/-!
Two perpendicular lines through o admit nontrivial restrictions of
powers of g. Squaring the two powers gives translations along the
respective lines. A common multiple rules out both translations.
The cyclic group has at most one involution, so the two restrictions
come from the same half-turn, and g fixes o.
-/
noncomputable section
namespace Poly.HalfOdd
open Set Hepta Complex
open scoped ComplexConjugate
variable {g : Iso} {o d : ℂ}

private theorem lin_square (hd : d ≠ 0) (h : lin g d = d ∨ lin g d = -d) (z : ℂ) :
    lin (g*g) z = z := by
  obtain ⟨x,b,hx⟩ := iso_form g
  have hl (v) : lin g v = x * (if b then conj v else v) := by
    rw [lin,IsometryEquiv.toRealLinearIsometryEquiv_apply,hx v,add_sub_cancel_left]
  rw [lin_mul,hl,hl]
  cases b
  · simp only [Bool.false_eq_true,ite_false]
    simp only [hl,Bool.false_eq_true,ite_false] at h
    rcases h with h|h
    · have he : (x:ℂ) = 1 := mul_right_cancel₀ hd (by rw [h,one_mul])
      rw [he,one_mul,one_mul]
    · have he : (x:ℂ) = -1 := mul_right_cancel₀ hd (by rw [h,neg_one_mul])
      rw [he,neg_one_mul,neg_one_mul,neg_neg]
  · simp only [ite_true,map_mul,conj_conj,← mul_assoc,mul_conj,normSq_eq_norm_sq,
      Circle.norm_coe,one_pow,ofReal_one,one_mul]

private theorem along_square (hd : d ≠ 0) {t : ℝ} (ht : g o = o + t • d)
    (h : (t ≠ 0 ∧ lin g d = d) ∨ lin g d = -d) :
    ∃ u : ℝ, (∀ z, (g*g) z = z + u • d) ∧ (u = 0 → lin g d = -d) := by
  have hh (z : ℂ) : (g*g) z = g (g o) + (z-o) := by
    have hs := lin_square hd (h.imp_left And.right) (z-o)
    rw [← hs, ← IsometryEquiv.mul_apply,← iso_move,add_sub_cancel]
  rcases h with ⟨hne,he⟩|he
  · refine ⟨t+t,?_,fun hz => (hne (by linarith)).elim⟩
    intro z
    rw [hh,ht,iso_move,ht,map_smul,he,add_smul]
    abel
  · refine ⟨0,?_,fun _ => he⟩
    intro z
    rw [hh,ht,iso_move,ht,map_smul,he,smul_neg,zero_smul]
    abel

private theorem stabilizer_power (hd : d ≠ 0) (hs : Stabilizes g o d) :
    ∃ (i : ℤ) (u : ℝ), i ≠ 0 ∧ (g^i ≠ 1) ∧ (∃ t : ℝ, (g^i) o = o+t • d) ∧
      (∀ z, ((g^i)*(g^i)) z = z + u • d) ∧ (u = 0 → lin (g^i) d = -d) := by
  obtain ⟨i,t,ht,h⟩ := hs
  obtain ⟨u,hu,hu'⟩ := along_square hd ht h
  have he : g^i ≠ 1 := by
    intro e
    rw [e,lin_one] at h
    rcases h with ⟨hne,_⟩|h
    · rw [e] at ht
      change o = o + t • d at ht
      exact smul_ne_zero hne hd (add_eq_left.mp ht.symm)
    · exact hd ((mul_eq_zero.mp (show 2*d = 0 by linear_combination h)).resolve_left two_ne_zero)
  exact ⟨i,u,fun hi => he (by rw [hi,zpow_zero]),he,⟨t,ht⟩,hu,hu'⟩

private theorem translated_zpow {v : ℂ} (hg : ∀ z, g z = z+v) (i : ℤ) (z : ℂ) :
    (g^i) z = z + i • v := by
  induction i using Int.induction_on with
  | zero => rw [zpow_zero,zero_smul,add_zero]; rfl
  | succ n ih =>
    rw [add_comm (n:ℤ),zpow_add,zpow_one,IsometryEquiv.mul_apply,hg,ih,add_smul,one_smul]
    abel
  | pred n ih =>
    apply g.injective
    rw [← IsometryEquiv.mul_apply,show g * g ^ (-(n:ℤ) - 1) = g ^ (-(n:ℤ)) by
      simpa using (zpow_add g 1 (-(n:ℤ) - 1)).symm,ih,hg,sub_smul,one_smul]
    abel

private theorem power_odd {i : ℤ} (hn : g^i ≠ 1) (h : g^i * g^i = 1) :
    ∃ k : ℤ, i+i = (orderOf g:ℤ)*(2*k+1) := by
  rw [← zpow_add,← orderOf_dvd_iff_zpow_eq_one] at h
  obtain ⟨k,hk⟩ := h
  rcases Int.even_or_odd k with ⟨t,rfl⟩|⟨t,rfl⟩
  · exfalso
    apply hn
    rw [← orderOf_dvd_iff_zpow_eq_one]
    exact ⟨t,by linarith⟩
  · exact ⟨t,hk⟩

private theorem involutions {i j : ℤ} (hi : g^i ≠ 1) (hj : g^j ≠ 1)
    (hi' : g^i * g^i = 1) (hj' : g^j * g^j = 1) : g^i = g^j := by
  obtain ⟨u,hu⟩ := power_odd hi hi'
  obtain ⟨v,hv⟩ := power_odd hj hj'
  rw [← mul_inv_eq_one,← zpow_sub,← orderOf_dvd_iff_zpow_eq_one]
  exact ⟨u-v,by linarith⟩

private theorem fixed_unique (hx : lin g 1 = -1) (hy : lin g I = -I)
    {x y : ℂ} (hx' : g x = x) (hy' : g y = y) : x = y := by
  have h (v : ℂ) : lin g v = -v := by
    have he : v.re • (1:ℂ) + v.im • I = v := by
      rw [real_smul,mul_one,real_smul,re_add_im]
    rw [← he,map_add,map_smul,map_smul,hx,hy,smul_neg,smul_neg,neg_add]
  have h' : y + -(x-y) = x := by rw [← h,← hy',← iso_move,hy',add_sub_cancel,hx']
  exact sub_eq_zero.mp ((mul_eq_zero.mp (show 2 * (x-y) = 0 by linear_combination -h')).resolve_left
    two_ne_zero)

theorem stabilizers_fix (hh : Stabilizes g o 1) (hv : Stabilizes g o I) : g o = o := by
  obtain ⟨i,u,hi,hi',⟨a,ha⟩,hu,hu'⟩ := stabilizer_power one_ne_zero hh
  obtain ⟨j,v,hj,hj',⟨b,hb⟩,hw,hw'⟩ := stabilizer_power I_ne_zero hv
  have he : (g^i*g^i)^j = (g^j*g^j)^i := by
    rw [← zpow_add,← zpow_add,← zpow_mul,← zpow_mul]
    congr 1
    ring
  have ht := congrArg (fun k : Iso => k 0) he
  rw [translated_zpow hu,translated_zpow hw,zero_add,zero_add] at ht
  have hx : (j:ℝ)*u = 0 := by simpa using congrArg re ht
  have hy : (i:ℝ)*v = 0 := by simpa using (congrArg im ht).symm
  have hz := (mul_eq_zero.mp hx).resolve_left (Int.cast_ne_zero.mpr hj)
  have hz' := (mul_eq_zero.mp hy).resolve_left (Int.cast_ne_zero.mpr hi)
  have h := involutions hi' hj' (IsometryEquiv.ext fun z => by rw [hu,hz,zero_smul,add_zero]; rfl)
    (IsometryEquiv.ext fun z => by rw [hw,hz',zero_smul,add_zero]; rfl)
  rw [← h] at hb
  have hof : (g^i) o = o := by
    apply Complex.ext
    · rw [hb]; simp
    · rw [ha]; simp
  have hg : (g^i) (g o) = g o := by
    rw [← IsometryEquiv.mul_apply, ((Commute.refl g).zpow_left i).eq,
      IsometryEquiv.mul_apply,hof]
  exact fixed_unique (hu' hz) (h.symm ▸ hw' hz') hg hof

end Poly.HalfOdd
