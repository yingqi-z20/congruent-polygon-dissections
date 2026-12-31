module

public import Poly.TriAxisSeries

@[expose] public section

/-! Eliminate the reflected jump sums without assuming any motion matrix
invertible. We divide the oblique endpoint count in the paper by two.
The argument includes the case d = 0, when every piece meets the apex. -/
noncomputable section
namespace Poly.TriAxis
open AddMonoidAlgebra

/-- Constraints obtained from the copies in the two vertical orientations.
The base is normalized to have length one for the measurement of widths. -/
structure Data (k : ℕ) where
  A : Series
  B : Series
  J : Series
  U : Series
  H : ℝ
  d : ℝ
  c : ℝ
  s : ℝ
  height : d + H = 1
  positive : 0 < H
  rangeA : Band A 0 d
  rangeB : Band B 0 d
  intA : ∀ x, ∃ n : ℕ, A.coeff x = n
  intB : ∀ x, ∃ n : ℕ, B.coeff x = n
  base : A.coeff 0 = c
  apex : A.coeff d = s
  no_apex : B.coeff d = 0
  base_pos : 0 < c
  apex_pos : 0 < s
  apex_bound : s ≤ 2
  width : ∀ x, 0 ≤ x → x ≤ d → A.coeff x ≤ c*(1-x)
  count : mass A + mass B = k
  horizontal : A*J - Y H*B*rev J = 1
  oblique : A*U + Y H*B*rev U = 1 - Y 1

namespace Data
variable {k : ℕ} (w : Data k)

def R := Y w.d * rev w.A
def S := Y w.d * rev w.B
def D := w.A*w.R - w.B*w.S
def F := w.R + w.B
def rate := w.s / w.c
def L := C w.rate * w.U

theorem nonnegB (x : ℝ) : 0 ≤ w.B.coeff x := by
  obtain ⟨n,hn⟩ := w.intB x
  rw [hn]
  positivity

theorem rangeR : Band w.R 0 w.d := w.rangeA.reflect
theorem rangeS : Band w.S 0 w.d := w.rangeB.reflect
theorem rangeF : Band w.F 0 w.d := w.rangeR.add w.rangeB
theorem rangeD : Band w.D 0 (w.d+w.d) := by
  simpa only [D,zero_add] using (w.rangeA.mul w.rangeR).sub (w.rangeB.mul w.rangeS)

theorem R_lo : w.R.coeff 0 = w.s := by simp [R,w.apex]
theorem R_hi : w.R.coeff w.d = w.c := by simp [R,w.base]
theorem S_lo : w.S.coeff 0 = 0 := by simp [S,w.no_apex]
theorem S_hi : w.S.coeff w.d = w.B.coeff 0 := by simp [S]

theorem D_lo : w.D.coeff 0 = w.c*w.s := by
  rw [D,coeff_sub_apply,w.rangeA.at_zero w.rangeR,w.rangeB.at_zero w.rangeS,
    w.base,w.R_lo,w.S_lo,mul_zero,sub_zero]

theorem D_hi : w.D.coeff (w.d+w.d) = w.c*w.s := by
  rw [D,coeff_sub_apply,w.rangeA.hi w.rangeR,w.rangeB.hi w.rangeS,
    w.apex,w.R_hi,w.no_apex,zero_mul,sub_zero,mul_comm]

theorem F_start : w.F.coeff 0 = w.s + w.B.coeff 0 := by simp [F,w.R_lo]
theorem F_hi : w.F.coeff w.d = w.c := by simp [F,w.R_hi,w.no_apex]
theorem F_ne : w.F ≠ 0 := series_ne (w.F_hi.trans_ne w.base_pos.ne')
theorem D_ne : w.D ≠ 0 := series_ne
  (w.D_lo.trans_ne (mul_pos w.base_pos w.apex_pos).ne')

theorem F_mass : mass w.F = k := by simp [F,R,w.count]

private theorem reverse₁ : Y 1 * rev w.A = Y w.H*w.R := by
  rw [R,← mul_assoc,Y_mul,add_comm,w.height]

private theorem reverse₂ : Y 1 * rev (Y w.H) * rev w.B = w.S := by
  rw [rev_Y,Y_mul,show 1 + -w.H = w.d by linarith [w.height],S]

theorem DJ : w.D*w.J = w.R + Y 1*w.B := by
  have h := congrArg (fun f : Series => Y 1 * rev f) w.horizontal
  simp only [map_sub,map_mul,rev_rev,map_one,mul_one] at h
  rw [mul_sub,← mul_assoc,← mul_assoc,← mul_assoc,w.reverse₁,w.reverse₂] at h
  unfold D
  linear_combination w.R * w.horizontal + w.B * h

theorem DU : w.D*w.U = (1-Y 1)*w.F := by
  have h := congrArg (fun f : Series => Y 1 * rev f) w.oblique
  simp only [map_add,map_sub,map_mul,rev_rev,map_one] at h
  rw [mul_add,← mul_assoc,← mul_assoc,← mul_assoc,w.reverse₁,w.reverse₂,
    mul_sub,mul_one,rev_Y,Y_mul,add_neg_cancel,Y_zero] at h
  unfold D F
  linear_combination w.R * w.oblique - w.B * h

theorem determinant : w.D*(w.F*w.J + w.B*w.U) = w.F*w.F := by
  have he : w.R = w.F - w.B := by rw [F,add_sub_cancel_right]
  have h := w.DJ
  rw [he] at h
  linear_combination w.F * h + w.B * w.DU

private theorem factor_constant :
    ∃ t : ℝ, C t * w.D = w.F*w.F ∧ w.F*w.J + w.B*w.U = C t := by
  have h := w.rangeD.constant (w.D_lo.trans_ne (mul_pos w.base_pos w.apex_pos).ne')
    (w.D_hi.trans_ne (mul_pos w.base_pos w.apex_pos).ne')
    (Q := w.F*w.J + w.B*w.U)
    (by rw [w.determinant]; simpa using w.rangeF.mul w.rangeF)
  exact ⟨_,by rw [← h,mul_comm,w.determinant],h⟩

theorem F_lo : w.F.coeff 0 = w.c := by
  obtain ⟨t,ht,_⟩ := w.factor_constant
  have h := congrArg (fun P : Series => P.coeff 0) ht
  have g := congrArg (fun P : Series => P.coeff (w.d+w.d)) ht
  simp only [coeff_C_mul,w.D_lo,w.rangeF.at_zero w.rangeF] at h
  simp only [coeff_C_mul,w.D_hi,w.rangeF.hi w.rangeF,w.F_hi] at g
  have hpos : 0 < w.F.coeff 0 := by
    rw [w.F_start]
    exact add_pos_of_pos_of_nonneg w.apex_pos (w.nonnegB _)
  exact (mul_self_inj_of_nonneg hpos.le w.base_pos.le).mp (h.symm.trans g)

theorem rate_pos : 0 < w.rate := div_pos w.apex_pos w.base_pos

theorem D_eq : w.D = C w.rate * (w.F*w.F) := by
  obtain ⟨t,ht,_⟩ := w.factor_constant
  have h := congrArg (fun P : Series => P.coeff 0) ht
  simp only [coeff_C_mul,w.D_lo,w.rangeF.at_zero w.rangeF,w.F_lo] at h
  have hc := w.base_pos.ne'
  have he : w.rate*t = 1 := by
    apply mul_right_cancel₀ hc
    unfold rate
    field_simp
    exact mul_left_cancel₀ hc (by linarith)
  rw [← ht,← mul_assoc,← map_mul,he,map_one,one_mul]

theorem reverse_R : Y w.d * rev w.R = w.A := by
  rw [R,map_mul,rev_rev,rev_Y,← mul_assoc,Y_mul,add_neg_cancel,Y_zero,one_mul]

private theorem reverse_S : Y w.d * rev w.S = w.B := by
  rw [S,map_mul,rev_rev,rev_Y,← mul_assoc,Y_mul,add_neg_cancel,Y_zero,one_mul]

private theorem reverse_D : Y w.d * Y w.d * rev w.D = w.D := by
  rw [D,map_sub,map_mul,map_mul,mul_sub,mul_mul_mul_comm,mul_mul_mul_comm (Y _) (Y _),
    w.reverse_R,w.reverse_S]
  change w.R*w.A - w.S*w.B = _
  ring

theorem F_symm : w.A + w.S = w.F := by
  have h := w.reverse_D
  rw [w.D_eq,map_mul,rev_C,map_mul,mul_left_comm,mul_mul_mul_comm (Y _) (Y _)] at h
  have hg : Y w.d * rev w.F = w.A + w.S := by rw [F,map_add,mul_add,w.reverse_R,S]
  rw [hg] at h
  have hne : C w.rate ≠ 0 := series_ne
    (show (C w.rate).coeff 0 ≠ 0 by simp [coeff_C,w.rate_pos.ne'])
  have ht := mul_left_cancel₀ hne h
  have hh : (w.A + w.S - w.F) * (w.A + w.S + w.F) = 0 := by linear_combination ht
  have hplus : w.A + w.S + w.F ≠ 0 := by
    apply series_ne (x := 0)
    simp only [coeff_add,add_apply,w.base,w.S_lo,w.F_lo]
    linarith [w.base_pos]
  exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_right hplus)

theorem difference : w.A - w.B = C w.rate * w.F := by
  apply mul_right_cancel₀ w.F_ne
  have h := w.D_eq
  unfold D at h
  have hr : w.R = w.F - w.B := by rw [F,add_sub_cancel_right]
  have hs : w.S = w.F - w.A := by rw [← w.F_symm,add_sub_cancel_left]
  rw [hr,hs] at h
  linear_combination h

theorem FL : w.F*w.L = 1-Y 1 := by
  apply mul_right_cancel₀ w.F_ne
  have h := w.DU
  rw [w.D_eq] at h
  unfold L
  linear_combination h

theorem bezout : w.B*w.L + C w.rate*w.F*w.J = 1 := by
  apply mul_left_cancel₀ w.D_ne
  rw [mul_one]
  unfold L
  linear_combination C w.rate * w.determinant - w.D_eq

end Data
end Poly.TriAxis
