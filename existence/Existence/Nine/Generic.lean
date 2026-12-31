module

public import Existence.Nine.Defs
public import Mathlib.SetTheory.Cardinal.Subfield

/-! The countable coordinate field and its exceptional lines.
A single full-measure domain works for all translates and group images. -/

@[expose] public section
noncomputable section
namespace Existence.Nine
open Poly.Winding Complex DihedralGroup MeasureTheory

theorem U_mem : U ∈ Kset := Subfield.subset_closure (by simp)
theorem I_mem : I ∈ Kset := Subfield.subset_closure (by simp)

theorem conj_mem_K {x : ℂ} (hx : x ∈ Kset) : (starRingEnd ℂ) x ∈ Kset := by
  have h : Kset ≤ Kset.comap (starRingEnd ℂ) := by
    apply Subfield.closure_le.mpr
    intro a ha
    change (starRingEnd ℂ) a ∈ Kset
    rcases Set.mem_insert_iff.mp ha with rfl | h
    · rw [conj_U]
      exact Kset.sub_mem (Kset.neg_mem (pow_mem U_mem 2)) (pow_mem U_mem 5)
    · rw [Set.mem_singleton_iff.mp h, conj_I]
      exact Kset.neg_mem I_mem
  exact h hx

theorem eval_mem (a : Z6) : a.eval ∈ Kset := by
  unfold Z6.eval
  repeat' first | apply Kset.add_mem | apply Kset.mul_mem | apply Kset.intCast_mem
                | exact Kset.pow_mem U_mem _ | exact U_mem

theorem point_mem (x i : ℕ) : point x i ∈ Kset := Kset.div_mem (eval_mem _) (ofNat_mem Kset 18)
theorem mid_mem : mid ∈ Kset := Kset.div_mem (Kset.add_mem Kset.one_mem U_mem) (ofNat_mem Kset 2)
theorem vv_mem : vv ∈ Kset := Kset.div_mem (eval_mem _) (ofNat_mem Kset 18)

theorem gf_mem (h : H) {x : ℂ} (hx : x ∈ Kset) : gf h x ∈ Kset := by
  cases h
  · exact Kset.mul_mem (pow_mem U_mem _) hx
  · exact Kset.mul_mem (pow_mem U_mem _) (conj_mem_K hx)

theorem Vz_re : Table.Vz.eval.re = 0 := Z6.re_zero (by decide +kernel)

theorem Vz_im : 0 < Table.Vz.eval.im := by
  have hv : (Z6.rot 1 Table.Vz).eval.re < 0 := Z6.re_neg (by decide +kernel)
  rw [Z6.eval_rot, pow_one, mul_re, Vz_re, mul_zero, zero_sub, neg_lt_zero] at hv
  have h : 0 < U.im := by
    rw [U, Hepta.root, Hepta.cis, exp_ofReal_mul_I_im]
    have hstep := Hepta.step_bounds (show 5 ≤ 9 by decide)
    exact Real.sin_pos_of_pos_of_lt_pi hstep.1 (by linarith [hstep.2, Real.pi_pos])
  exact pos_of_mul_pos_right hv h.le

theorem conj_vv : (starRingEnd ℂ) vv = -vv := by
  have he : Table.Vz.bar.eval = Table.Vz.neg.eval :=
    Z6.eval_of_beq (by decide +kernel)
  rw [Z6.eval_bar, Z6.eval_neg] at he
  rw [vv, map_div₀, he, map_ofNat, neg_div]

theorem label_eval (i : H) : (Table.labelV (idx i)).eval / 18 = gf i vv := by
  cases i with
  | r k =>
    have h : Nat.blt k.val 9 = true := Nat.blt_eq.mpr (ZMod.val_lt k)
    simp only [idx, Table.labelV, h, Bool.cond_true, Z6.eval_rot, gf, vv, mul_div_assoc]
  | sr k =>
    have h : Nat.blt (9 + (-k).val) 9 = false := by
      apply Bool.eq_false_iff.mpr
      intro he
      have := Nat.blt_eq.mp he
      omega
    simp only [idx, Table.labelV, h, Bool.cond_false, Z6.eval_neg, Z6.eval_rot, gf, conj_vv]
    rw [show Nat.sub (9 + (-k).val) 9 = (-k).val from Nat.add_sub_cancel_left _ _,
      neg_div, mul_div_assoc, mul_neg, vv]

theorem Γ_mem {a : ℂ} (ha : a ∈ Γ) : a ∈ Kset := by
  induction ha using AddSubgroup.closure_induction with
  | mem x hx =>
    obtain ⟨j, rfl⟩ := hx
    exact Kset.mul_mem vv_mem (Kset.pow_mem U_mem j)
  | zero => exact Kset.zero_mem
  | add _ _ _ _ hx hy => exact Kset.add_mem hx hy
  | neg _ _ hx => exact Kset.neg_mem hx

theorem conj_Γ {a : ℂ} (ha : a ∈ Γ) : (starRingEnd ℂ) a ∈ Γ := by
  have hc : (starRingEnd ℂ) U = U ^ 8 := by
    apply mul_left_cancel₀ U_ne_zero
    rw [U_mul_conj, ← pow_succ', U_pow_nine]
  induction ha using AddSubgroup.closure_induction with
  | mem x hx =>
    obtain ⟨j, rfl⟩ := hx
    rw [map_mul, conj_vv, map_pow, hc, ← pow_mul, neg_mul]
    exact Γ.neg_mem (mem_gen vv U _)
  | zero => rw [map_zero]; exact Γ.zero_mem
  | add _ _ _ _ hx hy => rw [map_add]; exact Γ.add_mem hx hy
  | neg _ _ hx => rw [map_neg]; exact Γ.neg_mem hx

theorem gf_Γ (h : H) {a : ℂ} (ha : a ∈ Γ) : gf h a ∈ Γ := by
  cases h
  · exact Existence.mul_mem (by decide) U_prim ha _
  · exact Existence.mul_mem (by decide) U_prim (conj_Γ ha) _

theorem U4_re : (U ^ 4).re = -cr := by
  rw [U, Hepta.root_pow, Hepta.cis, exp_ofReal_mul_I_re, Hepta.step]
  norm_num
  rw [show 4 * (2 * Real.pi / 9) = Real.pi - Real.pi / 9 by ring, Real.cos_pi_sub]
  rfl

private theorem conj_U4 : (starRingEnd ℂ) (U^4) = U ^ 5 := by
  apply mul_right_cancel₀ (pow_ne_zero 4 U_ne_zero)
  rw [conj_U_pow, ← pow_add, U_pow_nine]

theorem U5_re : (U ^ 5).re = -cr := by rw [← conj_U4, conj_re, U4_re]

theorem cr_eq : (cr : ℂ) = -(U ^ 4 + U ^ 5) / 2 := by
  rw [← conj_U4, Complex.add_conj, U4_re, ofReal_mul, ofReal_neg, ofReal_ofNat]
  ring

theorem Cz_eval : Table.Cz.eval = 18 * (cr : ℂ) := by
  rw [cr_eq]
  norm_num [Table.Cz, Z6.eval, SZ.val, SZ.zero]
  ring

theorem cr_mem : (cr : ℂ) ∈ Kset := by
  rw [cr_eq]
  exact Kset.div_mem (Kset.neg_mem (Kset.add_mem (Kset.pow_mem U_mem _) (Kset.pow_mem U_mem _)))
    (ofNat_mem Kset 2)

theorem Kset_countable : Countable Kset :=
  Cardinal.mk_le_aleph0_iff.mp ((Subfield.cardinalMk_closure_le_max ({U, I} : Set ℂ)).trans
    (max_le Cardinal.mk_le_aleph0 le_rfl))

private def detLin (d : ℂ) : ℂ →ₗ[ℝ] ℝ := d.re • Complex.imLm - d.im • Complex.reLm
private def wall (p d : ℂ) : ℂ →ᵃ[ℝ] ℝ :=
  (detLin d).toAffineMap - AffineMap.const ℝ ℂ (detLin d p)

private theorem wall_apply (p d x : ℂ) : wall p d x = det d (x - p) := by
  change det d x - det d p = _
  simp only [det, sub_re, sub_im]
  ring

private theorem wall_ne (p d : ℂ) (hd : d ≠ 0) : wall p d ≠ 0 := by
  intro h
  have hv : wall p d (I * d + p) = 0 := DFunLike.congr_fun h _
  rw [wall_apply, add_sub_cancel_right] at hv
  have hp := Complex.normSq_pos.mpr hd
  simp only [Complex.normSq_apply] at hp
  simp only [det, mul_re, mul_im, I_re, I_im] at hv
  linarith

theorem offLines_D : Rounding.OffLines D := by
  let _ := Kset_countable
  refine ⟨Kset × Kset, inferInstance, fun i => wall i.1 i.2, ?_⟩
  intro x hx p hp d hd hd0
  rw [← wall_apply]
  exact hx (⟨p, hp⟩, ⟨d, hd⟩) (wall_ne p d hd0)

theorem ae_D : ∀ᵐ x ∂volume, x ∈ D := offLines_D.ae

variable {x a b c z : ℂ}

theorem add_D (hx : x ∈ D) (ha : a ∈ Kset) : x + a ∈ D := by
  intro p hp d hd hd0
  rw [show x + a - p = x - (p - a) by ring]
  exact hx _ (Kset.sub_mem hp ha) d hd hd0

theorem sub_D (hx : x ∈ D) (ha : a ∈ Kset) : x - a ∈ D := by
  rw [sub_eq_add_neg]
  exact add_D hx (Kset.neg_mem ha)

theorem re_ne_D (hx : x ∈ D) (ha : a ∈ Kset) : x.re ≠ a.re := by
  have h := hx a ha I I_mem I_ne_zero
  apply Ne.symm
  simpa [det, sub_eq_zero] using h

theorem good_D (hz : z ∈ D) (ha : a ∈ Kset) (hb : b ∈ Kset) (hc : c ∈ Kset)
    (hp : 0 < det (b-a) (c-a)) : Good z a b c := by
  have rot (u v w : ℂ) (h : 0 < det (v-u) (w-u)) : v-u ≠ 0 := by
    intro he
    simp [he,det] at h
  have hp' : 0 < det (c-b) (a-b) := by rwa [det_rotate]
  have hp'' : 0 < det (a-c) (b-c) := by rwa [det_rotate]
  exact ⟨re_ne_D hz ha, re_ne_D hz hb, re_ne_D hz hc,
    hz a ha _ (Kset.sub_mem hb ha) (rot _ _ _ hp),
    hz b hb _ (Kset.sub_mem hc hb) (rot _ _ _ hp'),
    hz c hc _ (Kset.sub_mem ha hc) (rot _ _ _ hp'')⟩

theorem det_gf (h : H) (a b : ℂ) :
    det (gf h a) (gf h b) = (sgn h : ℝ) * det a b := by
  have hm (k : ℕ) (a b : ℂ) : det (U ^ k * a) (U ^ k * b) = det a b := by
    have he : Complex.normSq (U ^ k) = 1 := by rw [normSq_eq_norm_sq,norm_pow,norm_U]; simp
    rw [Complex.normSq_apply] at he
    simp only [det, mul_re, mul_im]
    linear_combination (a.re*b.im-a.im*b.re) * he
  cases h
  · simp [gf, sgn, hm]
  · simp only [gf, sgn, hm]
    simp [det]
    ring

theorem gf_D (h : H) (x : ℂ) : gf h x ∈ D ↔ x ∈ D := by
  have f (k : H) (z : ℂ) (hz : z ∈ D) : gf k z ∈ D := by
    intro p hp d hd hd0 he
    apply hz _ (gf_mem k⁻¹ hp) _ (gf_mem k⁻¹ hd)
    · intro heq
      apply hd0
      have heq' : gf k (gf k⁻¹ d) = gf k 0 := congrArg (gf k) heq
      rwa [gf_inv', ← g_apply, map_zero] at heq'
    · rw [show z - gf k⁻¹ p = gf k⁻¹ (gf k z - p) by rw [gf_sub,gf_inv],
        det_gf, he, mul_zero]
  refine ⟨fun hx => ?_, f h x⟩
  simpa only [gf_inv] using f h⁻¹ _ hx

end Existence.Nine
