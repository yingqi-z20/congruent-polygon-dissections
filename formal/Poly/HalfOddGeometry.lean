module

public import Poly.Sector
public import Poly.HalfOddTriangle

@[expose] public section

/-! Geometry of the half of the regular (2m+1)-gon above the real axis.
The left endpoint of the horizontal base is the midpoint of the edge
joining the vertices of indices m and m+1. -/
noncomputable section
namespace Poly.HalfOdd
open Set Hepta Complex TriGrid
open scoped ComplexConjugate Real

def upper (n : ℕ) := frame n 1 ∩ {z : ℂ | 0 ≤ z.im}

def vertex (m j : ℕ) : ℂ := root (2*m+1) ^ j

def foot (m : ℕ) : ℂ := ((vertex m m).re : ℂ)

def rise (m : ℕ) : ℝ := (vertex m m).im

def width (m : ℕ) : ℝ := 1 - (vertex m m).re

variable {m j : ℕ}

@[simp] theorem vertex_zero (m : ℕ) : vertex m 0 = 1 := pow_zero _
@[simp] theorem vertex_one (m : ℕ) : vertex m 1 = root (2*m+1) := pow_one _
@[simp] theorem vertex_norm (m j : ℕ) : ‖vertex m j‖ = 1 := by
  rw [vertex,root_pow,cis_norm]

theorem vertex_conj (m : ℕ) {j k : ℕ} (h : j+k = 2*m+1) :
    vertex m k = conj (vertex m j) := by
  rw [← inv_eq_conj (vertex_norm m j)]
  apply eq_inv_of_mul_eq_one_right
  rw [vertex,vertex,← pow_add,h,(root_primitive (by omega : 0 < 2*m+1)).pow_eq_one]

theorem vertex_middle_conj (m : ℕ) : vertex m (m+1) = conj (vertex m m) :=
  vertex_conj m (by omega)

theorem vertex_upper {j : ℕ} (hj : 0 < j) (hm : j ≤ m) : 0 < (vertex m j).im := by
  rw [vertex,root_pow,cis,exp_ofReal_mul_I_im]
  apply Real.sin_pos_of_pos_of_lt_pi
  · exact mul_pos (by exact_mod_cast hj) (sec_step_bounds (by omega)).1
  · rw [Hepta.step,← mul_div_assoc]
    apply (div_lt_iff₀ (by positivity)).mpr
    have h : 2 * (j:ℝ) < (↑(2*m+1 : ℕ) : ℝ) := by exact_mod_cast (show 2*j < 2*m+1 by omega)
    linarith [mul_lt_mul_of_pos_right h Real.pi_pos]

theorem vertex_top (hj : j ≤ m) : 0 ≤ (vertex m j).im := by
  by_cases h : j = 0
  · simp [h]
  · exact (vertex_upper (by omega) hj).le

theorem vertex_lower (hj : m < j) (hj' : j < 2*m+1) : (vertex m j).im < 0 := by
  rw [vertex_conj m (j := 2*m+1-j) (by omega),conj_im,neg_neg_iff_pos]
  exact vertex_upper (by omega) (by omega)

theorem vertex_left (hm : 0 < m) : (vertex m m).re < 0 := by
  rw [vertex,root_pow,cis,exp_ofReal_mul_I_re]
  apply Real.cos_neg_of_pi_div_two_lt_of_lt
  · rw [Hepta.step,← mul_div_assoc]
    apply (lt_div_iff₀ (by positivity)).mpr
    push_cast
    have h : (1:ℝ) ≤ m := by exact_mod_cast hm
    nlinarith [Real.pi_pos]
  · rw [Hepta.step,← mul_div_assoc]
    apply (div_lt_iff₀ (by positivity)).mpr
    push_cast
    nlinarith [Real.pi_pos]

theorem rise_pos (hm : 0 < m) : 0 < rise m := vertex_upper hm le_rfl

theorem width_pos (hm : 0 < m) : 0 < width m := sub_pos.mpr ((vertex_left hm).trans zero_lt_one)

@[simp] theorem foot_re (m : ℕ) : (foot m).re = (vertex m m).re := rfl
@[simp] theorem foot_im (m : ℕ) : (foot m).im = 0 := rfl

theorem foot_mid (m : ℕ) : (1/2:ℝ) • vertex m m + (1/2:ℝ) • vertex m (m+1) = foot m := by
  rw [vertex_middle_conj]
  apply Complex.ext <;> simp; ring

theorem base_eq (m : ℕ) : (1 : ℂ) = foot m + width m • (1:ℂ) := by
  apply Complex.ext <;> simp [width]

theorem half_side_eq (m : ℕ) : vertex m m = foot m + rise m • I := by
  rw [rise,foot,real_smul, re_add_im]

theorem side_length (hm : 0 < m) (j : ℕ) :
    ‖vertex m (j+1) - vertex m j‖ = 2 * rise m := by
  have h (k : ℕ) : ‖vertex m (k+1)-vertex m k‖ = ‖root (2*m+1)-1‖ := by
    rw [vertex,vertex,pow_succ,← mul_sub_one,norm_mul,
      show ‖root (2*m+1)^k‖ = 1 from vertex_norm ..,one_mul]
  rw [h,← h m,vertex_middle_conj]
  have he : conj (vertex m m)-vertex m m = (2*rise m) • (-I) := by
    apply Complex.ext <;> simp [rise]; ring
  rw [he,norm_smul,Real.norm_of_nonneg (mul_nonneg zero_le_two (rise_pos hm).le),
    norm_neg,norm_I,mul_one]

theorem sec_ccw (hm : 0 < m) (j : ℕ) : 0 < ccw 0 (vertex m j) (vertex m (j+1)) := by
  have hn : normSq (vertex m j) = 1 := by rw [normSq_eq_norm_sq,vertex_norm,one_pow]
  have h : ccw 0 (vertex m j) (vertex m (j+1)) =
      normSq (vertex m j) * (root (2*m+1)).im := by
    simp only [ccw,sub_zero,vertex,pow_succ,mul_re,mul_im,normSq_apply]
    ring
  rw [h,hn,one_mul]
  exact sec_root_im_pos (by omega)

theorem cap_ccw (hm : 0 < m) : 0 < ccw 0 (vertex m m) (foot m) := by
  simp only [ccw,sub_zero,foot_re,foot_im,mul_zero,zero_sub]
  exact neg_pos.mpr (mul_neg_of_pos_of_neg (rise_pos hm) (vertex_left hm))

end Poly.HalfOdd
