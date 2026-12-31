module

public import Poly.RotationAngle
public import Poly.RotationSingle

@[expose] public section

/-! Angular coordinates at the vertex 1. The origin of the angular
coordinate is the oriented side to the next vertex. -/

noncomputable section
namespace Poly.Rotation
open Set Hepta Complex TriAxis
open scoped Real ComplexConjugate

variable {n : ℕ} {P : Set ℂ} {a z d u : ℂ} {t : ℝ}

def beta (n : ℕ) := π-step n
def base (n : ℕ) := dir n 1
def ray (n : ℕ) (t : ℝ) := cis t * base n

theorem beta_bounds (hn : 5 ≤ n) : 0 < step n ∧ step n < beta n ∧ beta n < π := by
  obtain ⟨h,h'⟩ := step_bounds hn
  unfold beta
  exact ⟨h,by linarith,by linarith⟩

theorem beta_pos (hn : 5 ≤ n) : 0 < beta n :=
  (beta_bounds hn).1.trans (beta_bounds hn).2.1

theorem base_ne (hn : 5 ≤ n) : base n ≠ 0 := dir_ne hn one_ne_zero

theorem ray_ne (hn : 5 ≤ n) (t : ℝ) : ray n t ≠ 0 := mul_ne_zero (cis_ne _) (base_ne hn)

theorem ray_zero (n : ℕ) : ray n 0 = base n := by rw [ray,cis_zero,one_mul]

theorem ray_step (n : ℕ) : ray n (step n) = adj n true (base n) := by
  rw [ray,mul_comm]; rfl

theorem ray_beta (n : ℕ) : ray n (beta n) = -adj n false (base n) := by
  rw [ray,beta,cis_pi_sub,neg_mul,mul_comm]; rfl

theorem ray_pi (n : ℕ) : ray n π = -base n := by rw [ray,cis_pi,neg_one_mul]

theorem ray_norm (n : ℕ) (t : ℝ) : ‖ray n t‖ = ‖root n-1‖ := by
  rw [ray,norm_mul,cis_norm,one_mul,base,dir,one_mul]

theorem im_cis_pos (ht : t ∈ Ioo (0:ℝ) π) : 0 < (cis t).im := by
  rw [cis,exp_ofReal_mul_I_im]
  exact Real.sin_pos_of_pos_of_lt_pi ht.1 ht.2

theorem height_ray (hn : 5 ≤ n) (ht : t ∈ Ioo (0:ℝ) π) :
    0 < height (base n) (ray n t) := by
  change 0 < (cis t * base n / base n).im
  rw [mul_div_cancel_right₀ _ (base_ne hn)]
  exact im_cis_pos ht

theorem backward (hn : 5 ≤ n) : (root n)⁻¹ ∈ crown n 1 := by
  rw [← one_div]
  exact crown_div one_ne_zero (show (1:ℂ) ∈ crown n 1 from rfl) (root_mem (by omega))

theorem prev_low (hn : 5 ≤ n) :
    Low (frame n 1) 1 (dir n ((root n)⁻¹)) := by
  intro y hy
  have he := height_line ((root n)⁻¹) (dir n ((root n)⁻¹)) 1
  rw [one_smul,add_dir,inv_mul_cancel₀ (sec_root_ne n)] at he
  rw [he]
  exact side_low hn one_ne_zero (backward hn) y hy

theorem forward (hn : 5 ≤ n) : Low (frame n 1) 1 (base n) :=
  side_low hn one_ne_zero (show (1:ℂ) ∈ crown n 1 from rfl)

theorem ray_prev (hn : 5 ≤ n) (t : ℝ) :
    height (dir n ((root n)⁻¹)) (ray n t) = (cis (t+step n)).im := by
  change (cis t * base n / dir n ((root n)⁻¹)).im = _
  rw [dir_mul n ((root n)⁻¹),← base,mul_div_mul_right _ _ (base_ne hn),div_inv_eq_mul,cis_add]
  rfl

theorem low_ray (hl : Low P z d) (hr : Ray P z u) : 0 ≤ height d u := by
  obtain ⟨_,x,hx,hm⟩ := hr
  have he := hl _ hm
  rw [map_add,map_smul,le_add_iff_nonneg_right,smul_eq_mul] at he
  exact nonneg_of_mul_nonneg_right he hx

theorem no_jump (hc : IsClosed P) (hl : Low P z d) (hu : height d u < 0) :
    jump P z u = 0 := by
  have hn (v) : ¬ Touch P z u v := fun h => hu.not_ge (low_ray hl (h.ray hc))
  rw [jump,bit_false (hn _),bit_false (hn _),sub_self]

theorem high_zero (hn : 5 ≤ n) (hc : IsClosed P) (hs : P ⊆ frame n 1)
    (ht : beta n < t) (ht' : t < π) : tip P 1 (ray n t) = 0 := by
  have hh : height (dir n ((root n)⁻¹)) (ray n t) < 0 := by
    rw [ray_prev hn,show t+step n = (t+step n-π)+π by ring,cis_add_pi,neg_im,neg_lt_zero]
    apply im_cis_pos
    unfold beta at ht
    exact ⟨by linarith,by linarith [(sec_step_bounds (by omega : 3 ≤ n)).2]⟩
  have hy : height (base n) (-ray n t) < 0 := by
    rw [map_neg,neg_lt_zero]
    exact height_ray hn ⟨(beta_pos hn).trans ht,ht'⟩
  rw [tip,no_jump hc (fun _ hy => prev_low hn _ (hs hy)) hh,
    no_jump hc (fun _ hy => forward hn _ (hs hy)) hy,add_zero,neg_zero]

theorem angle_at_zero (hn : 5 ≤ n) (hc : IsClosed P) (hs : P ⊆ frame n 1)
    (ht : -step n < t) (ht' : t < π) :
    half P 1 (base n) t = tip P 1 (ray n t) := by
  by_cases h : 0 ≤ t
  · rw [half,ite_eq_left (show t ∈ Ico (0:ℝ) π from ⟨h,ht'⟩)]; rfl
  rw [half,ite_eq_right (show t ∉ Ico (0:ℝ) π from fun he => h he.1)]
  have he : ray n (t+π) = -ray n t := by rw [ray,ray,cis_add_pi,neg_mul]
  have hh := high_zero hn hc hs (show beta n < t+π by unfold beta; linarith) (by linarith)
  rw [he,tip_neg] at hh
  exact hh.symm

theorem half_supported (hn : 5 ≤ n) (hc : IsClosed P) (hs : P ⊆ frame n 1)
    (ht : half P 1 (base n) t ≠ 0) : t ∈ Icc 0 (beta n) := by
  have hh := half_range ht
  refine ⟨hh.1,le_of_not_gt fun h => ht ?_⟩
  rw [half,ite_eq_left hh]
  exact high_zero hn hc hs h hh.2

theorem conj_ray (n : ℕ) (t : ℝ) : conj (ray n t) = ray n (beta n-t) := by
  have hr := sec_root_ne n
  have hconj : conj (cis t) = (cis t)⁻¹ := (inv_eq_conj (cis_norm t)).symm
  rw [ray,map_mul,hconj,ray,cis_sub,beta,cis_pi_sub,← root,base,dir,one_mul,map_sub,
    conj_root,map_one]
  have ht := cis_ne t
  field_simp
  ring

end Poly.Rotation
