module

public import Poly.Basic

@[expose] public section

/-! Closed triangular sectors in a regular polygon.  The basis of a sector
consists of the two adjacent unit radii, in counterclockwise order. -/

noncomputable section
namespace Poly
open Set Hepta Complex
variable {n : ℕ}

/-- The sector from the i-th vertex to the next one, including all edges. -/
def sec (n : ℕ) (i : Fin n) : Set ℂ :=
  convexHull ℝ {0, root n ^ i.val, root n ^ (i.val + 1)}

theorem sec_step_bounds (hn : 3 ≤ n) : 0 < step n ∧ step n < Real.pi := by
  have h : (2 : ℝ) < n := by exact_mod_cast (show 2 < n by omega)
  have h' : (0 : ℝ) < n := by linarith
  rw [step]
  exact ⟨div_pos (mul_pos zero_lt_two Real.pi_pos) h',
    (div_lt_iff₀ h').mpr (by rw [mul_comm]; exact mul_lt_mul_of_pos_left h Real.pi_pos)⟩

theorem sec_root_im_pos (hn : 3 ≤ n) : 0 < (root n).im := by
  rw [root, cis, exp_ofReal_mul_I_im]
  exact Real.sin_pos_of_pos_of_lt_pi (sec_step_bounds hn).1 (sec_step_bounds hn).2

theorem sec_root_ne (n : ℕ) : root n ≠ 0 :=
  norm_ne_zero_iff.mp ((cis_norm _).trans_ne one_ne_zero)

def secLinear (i : Fin n) : (ℝ × ℝ) →ₗ[ℝ] ℂ where
  toFun p := root n ^ i.val * ((p.1 : ℂ) + (p.2 : ℂ) * root n)
  map_add' p q := by simp only [Prod.fst_add, Prod.snd_add, ofReal_add]; ring
  map_smul' a p := by
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, ofReal_mul, RingHom.id_apply, real_smul]
    ring

theorem secLinear_bijective (hn : 3 ≤ n) (i : Fin n) :
    Function.Bijective (secLinear i) := by
  have hq := pow_ne_zero i.val (sec_root_ne n)
  have hr := (sec_root_im_pos hn).ne'
  constructor
  · intro p q e
    change root n ^ i.val * ((p.1 : ℂ) + p.2 * root n) =
      root n ^ i.val * ((q.1 : ℂ) + q.2 * root n) at e
    have em := mul_left_cancel₀ hq e
    have ey := congrArg im em
    simp only [add_im, ofReal_im, mul_im, ofReal_re, zero_mul, add_zero, zero_add] at ey
    have hy := mul_right_cancel₀ hr ey
    rw [hy, add_left_inj, ofReal_inj] at em
    exact Prod.ext em hy
  · intro z
    let w := z / root n ^ i.val
    let b := w.im / (root n).im
    refine ⟨(w.re - b*(root n).re, b), ?_⟩
    have e : ((w.re - b*(root n).re : ℝ) : ℂ) + b * root n = w := by
      apply Complex.ext
      · simp [mul_re]
      · simp [mul_im, b, div_mul_cancel₀ _ hr]
    change root n ^ i.val * (((w.re - b*(root n).re : ℝ) : ℂ) + b * root n) = z
    rw [e]
    exact mul_div_cancel₀ _ hq

/-- Oblique coordinates in the two adjacent radii. -/
def secEquiv (hn : 3 ≤ n) (i : Fin n) : (ℝ × ℝ) ≃L[ℝ] ℂ :=
  (LinearEquiv.ofBijective (secLinear i) (secLinear_bijective hn i)).toContinuousLinearEquiv

@[simp] theorem secEquiv_apply (hn : 3 ≤ n) (i : Fin n) (p : ℝ × ℝ) :
    secEquiv hn i p = root n ^ i.val * ((p.1:ℂ) + (p.2:ℂ)*root n) := rfl

theorem secEquiv_apply_smul (hn : 3 ≤ n) (i : Fin n) (p : ℝ × ℝ) :
    secEquiv hn i p = p.1 • root n ^ i.val + p.2 • root n ^ (i.val+1) := by
  rw [secEquiv_apply, pow_succ, real_smul, real_smul]
  ring

/-- Barycentric coordinates for the closed reference triangle. -/
theorem sec_ref_triangle :
    {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ 1} =
      convexHull ℝ {(0, 0), (1, 0), (0, 1)} := by
  apply Subset.antisymm
  · rintro ⟨x,y⟩ ⟨hx,hy,hs⟩
    change 0 ≤ x at hx
    change 0 ≤ y at hy
    change x + y ≤ 1 at hs
    have h := (convex_convexHull ℝ {(0,0), (1,0), (0,1)} : Convex ℝ
        (convexHull ℝ ({(0,0), (1,0), (0,1)} : Set (ℝ × ℝ)))).sum_mem
        (t := Finset.univ) (w := ![1 - (x+y),x,y]) (z := ![(0,0),(1,0),(0,1)])
        (by intro i _; fin_cases i <;> simp [hx, hy, hs])
        (by simp only [Fin.sum_univ_three]; change 1 - (x+y) + x + y = 1; ring)
        (by intro i _; apply subset_convexHull; fin_cases i <;> simp)
    simpa [Fin.sum_univ_three, Prod.smul_mk, Prod.mk_add_mk] using h
  · refine convexHull_min ?_ ?_
    · intro p hp
      simp only [mem_insert_iff, mem_singleton_iff] at hp
      rcases hp with rfl | rfl | rfl <;> simp
    rintro ⟨x,y⟩ ⟨hx,hy,hs⟩ ⟨u,v⟩ ⟨hu,hv,ht⟩ a b ha hb hab
    dsimp only [mem_ofPred_eq, Prod.smul_fst, Prod.smul_snd, Prod.fst_add,
      Prod.snd_add, smul_eq_mul] at *
    refine ⟨add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hu),
      add_nonneg (mul_nonneg ha hy) (mul_nonneg hb hv), ?_⟩
    change a*x + b*u + (a*y + b*v) ≤ 1
    linarith [mul_le_mul_of_nonneg_left hs ha, mul_le_mul_of_nonneg_left ht hb]

theorem sec_image (hn : 3 ≤ n) (i : Fin n) :
    secEquiv hn i '' {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ 1} = sec n i := by
  rw [sec_ref_triangle]
  change (secEquiv hn i).toLinearMap '' _ = _
  rw [LinearMap.image_convexHull]
  change convexHull ℝ (secEquiv hn i '' _) = _
  simp [image_insert_eq, sec, pow_succ]

theorem secEquiv_mem_sec (hn : 3 ≤ n) (i : Fin n) (p : ℝ × ℝ) :
    secEquiv hn i p ∈ sec n i ↔ 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1+p.2 ≤ 1 := by
  rw [← sec_image hn, (secEquiv hn i).injective.mem_set_image]
  rfl

theorem sec_ref_interior :
    interior {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ 1} =
      {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2 ∧ p.1 + p.2 < 1} := by
  let s : (ℝ × ℝ) →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ
  have hs : Function.Surjective s := fun x => ⟨(x,0), add_zero x⟩
  change interior (Prod.fst ⁻¹' Ici (0:ℝ) ∩ (Prod.snd ⁻¹' Ici (0:ℝ) ∩ s ⁻¹' Iic 1)) = _
  rw [interior_inter, interior_inter, s.interior_preimage hs,
    ← isOpenMap_fst.preimage_interior_eq_interior_preimage continuous_fst,
    ← isOpenMap_snd.preimage_interior_eq_interior_preimage continuous_snd,
    interior_Ici, interior_Iic]
  rfl

theorem secEquiv_mem_interior_sec (hn : 3 ≤ n) (i : Fin n) (p : ℝ × ℝ) :
    secEquiv hn i p ∈ interior (sec n i) ↔ 0 < p.1 ∧ 0 < p.2 ∧ p.1+p.2 < 1 := by
  rw [← sec_image hn]
  change _ ∈ interior ((secEquiv hn i).toHomeomorph '' _) ↔ _
  rw [← Homeomorph.image_interior, sec_ref_interior]
  exact (secEquiv hn i).injective.mem_set_image

theorem sector_cell (hn : 3 ≤ n) (i : Fin n) : Cell (sec n i) := by
  refine ⟨⟨_, ?_, rfl⟩, secEquiv hn i (1/3,1/3), (secEquiv_mem_interior_sec hn i _).mpr ?_⟩
  · simp
  · norm_num

theorem sec_vertex (hn : 0 < n) (j : ℕ) : root n ^ j ∈ crown n 1 :=
  (root_pow_n hn j).trans (one_pow _).symm

/-- The average of the n vertices is zero. -/
theorem sec_origin_mem (hn : 3 ≤ n) : (0:ℂ) ∈ frame n 1 := by
  have hn' : 0 < n := by omega
  have hn0 : (n:ℝ) ≠ 0 := by exact_mod_cast hn'.ne'
  have h := (convex_convexHull ℝ (crown n 1)).sum_mem
    (t := Finset.range n) (w := fun _ => (n:ℝ)⁻¹) (z := fun j => root n ^ j)
    (by intro _ _; positivity)
    (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_inv_cancel₀ hn0])
    (fun j _ => subset_convexHull _ _ (sec_vertex hn' j))
  have he := geom_sum_mul (root n) n
  rw [(root_primitive hn').pow_eq_one, sub_self] at he
  have hz := (mul_eq_zero.mp he).resolve_right
    (sub_ne_zero.mpr ((root_primitive hn').ne_one (by omega)))
  rwa [← Finset.smul_sum, hz, smul_zero] at h

theorem sec_sub_frame (hn : 3 ≤ n) (i : Fin n) : sec n i ⊆ frame n 1 := by
  apply convexHull_min _ (convex_convexHull ..)
  intro z hz
  simp only [mem_insert_iff, mem_singleton_iff] at hz
  rcases hz with rfl | rfl | rfl
  · exact sec_origin_mem hn
  · exact subset_convexHull _ _ (sec_vertex (by omega : 0 < n) i.val)
  · exact subset_convexHull _ _ (sec_vertex (by omega : 0 < n) (i.val+1))

theorem sec_root_re_bounds (hn : 3 ≤ n) : -1 < (root n).re ∧ (root n).re < 1 := by
  have h := sec_step_bounds hn
  rw [root, cis, exp_ofReal_mul_I_re, ← Real.cos_pi, ← Real.cos_zero]
  exact ⟨Real.strictAntiOn_cos ⟨h.1.le, h.2.le⟩ ⟨Real.pi_pos.le, le_rfl⟩ h.2,
    Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨h.1.le, h.2.le⟩ h.1⟩

/-- Among the nontrivial n-th roots, the two adjacent vertices have
largest real part. -/
theorem sec_re_le (hn : 3 ≤ n) {z : ℂ} (hz : z ∈ crown n 1) (hne : z ≠ 1) :
    z.re ≤ (root n).re := by
  have hn' : 0 < n := by omega
  let : NeZero n := ⟨hn'.ne'⟩
  obtain ⟨k,hk,rfl⟩ := (root_primitive hn').eq_pow_of_pow_eq_one
    (show z^n = 1 from Eq.trans hz (one_pow _))
  have hk0 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr (by rintro rfl; exact hne (pow_zero _))
  rw [root_pow, root, cis, cis, exp_ofReal_mul_I_re, exp_ofReal_mul_I_re]
  have hs := (sec_step_bounds hn).1
  by_cases h : (k:ℝ)*step n ≤ Real.pi
  · exact Real.cos_le_cos_of_nonneg_of_le_pi hs.le h
      (le_mul_of_one_le_left hs.le (by exact_mod_cast hk0))
  · have h' : ((k:ℝ)+1)*step n ≤ (n:ℝ)*step n :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hk) hs.le
    have he : (n:ℝ)*step n = 2*Real.pi :=
      mul_div_cancel₀ _ (by exact_mod_cast hn'.ne')
    rw [← Real.cos_two_pi_sub ((k:ℝ)*step n)]
    exact Real.cos_le_cos_of_nonneg_of_le_pi hs.le (by linarith) (by linarith)

/-- A linear functional normal to the side from q to q * root n. -/
def secScore (n : ℕ) (q : ℂ) : ℂ →ₗ[ℝ] ℝ := along q + along (q * root n)

theorem secScore_apply (n : ℕ) (q z : ℂ) :
    secScore n q z = (z/q).re + (z/(q * root n)).re := rfl

theorem secScore_left {q : ℂ} (hq : q ≠ 0) :
    secScore n q q = 1 + (root n).re := by
  rw [secScore_apply, div_mul_eq_div_div, div_self hq, one_re, one_div,
    inv_eq_conj (show ‖root n‖ = 1 from cis_norm _), conj_re]

theorem secScore_right {q : ℂ} (hq : q ≠ 0) :
    secScore n q (q * root n) = 1 + (root n).re := by
  rw [secScore_apply, div_self (mul_ne_zero hq (sec_root_ne n)),
    mul_div_cancel_left₀ _ hq, one_re, add_comm]

theorem secScore_strict (hn : 3 ≤ n) {q z : ℂ} (hq : q ∈ crown n 1)
    (hz : z ∈ crown n 1) (h₁ : z ≠ q) (h₂ : z ≠ q * root n) :
    secScore n q z < 1 + (root n).re := by
  have hq' := crown_ne hq (by omega) one_ne_zero
  have h₁' := sec_re_le hn (crown_div one_ne_zero hz hq)
    (mt (div_eq_one_iff_eq hq').mp h₁)
  have h₂' := sec_re_le hn (crown_div one_ne_zero hz (next_mem hq (by omega)))
    (mt (div_eq_one_iff_eq (mul_ne_zero hq' (sec_root_ne n))).mp h₂)
  rw [secScore_apply]
  exact add_lt_add_of_lt_of_le (h₁'.trans_lt (sec_root_re_bounds hn).2) h₂'

theorem secScore_bound (hn : 3 ≤ n) {q z : ℂ} (hq : q ∈ crown n 1)
    (hz : z ∈ frame n 1) : secScore n q z ≤ 1 + (root n).re := by
  have hq' := crown_ne hq (by omega) one_ne_zero
  refine convexHull_min (s := crown n 1) ?_
    (convex_halfSpace_le (secScore n q).isLinear (1 + (root n).re)) hz
  intro w hw
  change secScore n q w ≤ 1 + (root n).re
  by_cases h₁ : w = q
  · rw [h₁, secScore_left hq']
  by_cases h₂ : w = q * root n
  · rw [h₂, secScore_right hq']
  exact (secScore_strict hn hq hw h₁ h₂).le

theorem secScore_eval (hn : 3 ≤ n) (i : Fin n) (p : ℝ × ℝ) :
    secScore n (root n ^ i.val) (secEquiv hn i p) = (p.1+p.2) * (1+(root n).re) := by
  have h := pow_ne_zero i.val (sec_root_ne n)
  rw [secEquiv_apply_smul, pow_succ, map_add, map_smul, map_smul,
    secScore_left h, secScore_right h, smul_eq_mul, smul_eq_mul, add_mul]

/-- Difference of consecutive supporting functionals. -/
theorem secScore_diff (n : ℕ) (q z : ℂ) :
    secScore n q z - secScore n (q / root n) z = 2 * (z/q).im * (root n).im := by
  rw [secScore_apply, secScore_apply, div_mul_cancel₀ _ (sec_root_ne n),
    div_mul_eq_div_div, div_div_eq_mul_div, ← div_mul_eq_mul_div, div_eq_mul_inv (z/q),
    inv_eq_conj (show ‖root n‖ = 1 from cis_norm _), mul_re, mul_re, conj_re, conj_im]
  ring

/-- A point of the polygon lies in every sector whose normal is
maximizing. Comparisons with the two neighbours provide the two signs. -/
theorem sec_mem_of_max (hn : 3 ≤ n) (i : Fin n) {z : ℂ} (hz : z ∈ frame n 1)
    (hm : ∀ q ∈ crown n 1, secScore n q z ≤ secScore n (root n ^ i.val) z) :
    z ∈ sec n i := by
  have hn' : 0 < n := by omega
  have hq := sec_vertex hn' i.val
  have hq' := pow_ne_zero i.val (sec_root_ne n)
  have hr := sec_root_im_pos hn
  have h₁ := sub_nonpos.mpr (hm _ (next_mem hq hn'))
  have hd := secScore_diff n (root n ^ i.val * root n) z
  rw [mul_div_cancel_right₀ _ (sec_root_ne n)] at hd
  rw [hd] at h₁
  have hr' : root n ∈ crown n 1 := (root_primitive hn').pow_eq_one.trans (one_pow _).symm
  have h₂ := sub_nonneg.mpr (hm _ (crown_div one_ne_zero hq hr'))
  rw [secScore_diff] at h₂
  have h₃ := secScore_bound hn hq hz
  obtain ⟨p,rfl⟩ := (secEquiv hn i).surjective z
  rw [secEquiv_mem_sec]
  refine ⟨?_, ?_, ?_⟩
  · rw [secEquiv_apply, mul_div_mul_left _ _ hq', add_div,
      mul_div_cancel_right₀ _ (sec_root_ne n), div_eq_mul_inv,
      inv_eq_conj (show ‖root n‖ = 1 from cis_norm _), add_im, ofReal_im, add_zero,
      mul_im, ofReal_re, conj_im, ofReal_im, zero_mul, add_zero] at h₁
    exact nonneg_of_mul_nonpos_left
      (nonpos_of_mul_nonpos_right (nonpos_of_mul_nonpos_left h₁ hr) zero_lt_two) (neg_lt_zero.mpr hr)
  · rw [secEquiv_apply, mul_div_cancel_left₀ _ hq', add_im, ofReal_im, zero_add,
      mul_im, ofReal_re, ofReal_im, zero_mul, add_zero] at h₂
    exact nonneg_of_mul_nonneg_left
      (nonneg_of_mul_nonneg_right (nonneg_of_mul_nonneg_left h₂ hr) zero_lt_two) hr
  · rw [secScore_eval] at h₃
    exact (mul_le_mul_iff_left₀ (by linarith [(sec_root_re_bounds hn).1] :
      0 < 1 + (root n).re)).mp (by simpa only [one_mul] using h₃)

/-- The maximizer is unique for a point interior to its sector. -/
theorem sec_max_strict (hn : 3 ≤ n) (i : Fin n) {z q : ℂ} (hz : z ∈ interior (sec n i))
    (hq : q ∈ crown n 1) (hne : root n ^ i.val ≠ q) :
    secScore n q z < secScore n (root n ^ i.val) z := by
  have hn' : 0 < n := by omega
  have h₁ := sec_vertex hn' i.val
  have h₂ := next_mem h₁ hn'
  have ha := secScore_bound hn hq (subset_convexHull _ _ h₁)
  have hb := secScore_bound hn hq (subset_convexHull _ _ h₂)
  obtain ⟨p,rfl⟩ := (secEquiv hn i).surjective z
  obtain ⟨hx,hy,-⟩ := (secEquiv_mem_interior_sec hn i p).mp hz
  rw [secScore_eval, secEquiv_apply_smul, pow_succ, map_add, map_smul, map_smul,
    smul_eq_mul, smul_eq_mul, add_mul]
  by_cases h : root n ^ i.val = q * root n
  · have h' : root n ^ i.val * root n ≠ q := by
      intro e
      rw [h, mul_assoc, ← pow_two] at e
      have hsq : root n ^ 2 = root n ^ 0 := by
        rw [pow_zero]
        exact mul_left_cancel₀ (crown_ne hq hn' one_ne_zero) (e.trans (mul_one q).symm)
      have := (root_primitive hn').pow_inj (by omega : 2 < n) hn' hsq
      omega
    exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left ha hx.le)
      (mul_lt_mul_of_pos_left (secScore_strict hn hq h₂ h'
        (fun e => hne (mul_right_cancel₀ (sec_root_ne n) e))) hy)
  · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left (secScore_strict hn hq h₁ hne h) hx)
      (mul_le_mul_of_nonneg_left hb hy.le)

theorem sector_cover (hn : 3 ≤ n) : (⋃ i, sec n i) = frame n 1 := by
  have hn' : 0 < n := by omega
  let : NeZero n := ⟨hn'.ne'⟩
  refine Subset.antisymm (iUnion_subset (sec_sub_frame hn)) ?_
  intro z hz
  obtain ⟨q,hq,hm⟩ := exists_max_image (crown n 1) (fun q => secScore n q z)
    (crown_finite hn') ⟨1,rfl⟩
  obtain ⟨j,hj,rfl⟩ := (root_primitive hn').eq_pow_of_pow_eq_one
    (show q^n = 1 from Eq.trans hq (one_pow _))
  exact mem_iUnion.mpr ⟨⟨j,hj⟩, sec_mem_of_max hn _ hz hm⟩

theorem sector_apart (hn : 3 ≤ n) :
    Pairwise fun i j => Disjoint (interior (sec n i)) (interior (sec n j)) := by
  have hn' : 0 < n := by omega
  intro i j h
  have h' : root n ^ i.val ≠ root n ^ j.val :=
    fun e => h (Fin.ext ((root_primitive hn').pow_inj i.isLt j.isLt e))
  exact disjoint_left.mpr fun z hi hj =>
    (sec_max_strict hn i hi (sec_vertex hn' j.val) h').asymm
      (sec_max_strict hn j hj (sec_vertex hn' i.val) h'.symm)

/-- The n closed triangles cover the regular polygon and have disjoint interiors. -/
theorem sector_tiling (hn : 3 ≤ n) : Tiling (frame n 1) (sec n) :=
  ⟨sector_cover hn, sector_apart hn⟩

end Poly
