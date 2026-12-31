module

public import Poly.SignedDiagonal

@[expose] public section

/-! Integer-radius full and half sectors from `families/整数半径的扇区.md`.
For a half sector we only require h and ζh in the translation subgroup.
The midpoint of the outer edge need not belong to it. -/

noncomputable section
namespace Poly.Signed
open Set Hepta Complex Winding
open scoped ComplexConjugate

variable {Γ : AddSubgroup ℂ} {R : AddSubgroup Fn} {x y : ℂ} {n : ℕ}

def M (n : ℕ) (x : ℂ) := (x + root n*x) / 2

def W (n : ℕ) (x : ℂ) := tri 0 x (root n*x)
def halfW (n : ℕ) (x : ℂ) := tri 0 x (M n x)

theorem M_twice (n : ℕ) (x : ℂ) : (2:ℕ) • M n x = x + root n*x := by
  rw [two_smul,M]
  ring

theorem M_nsmul (n : ℕ) (x : ℂ) (j : ℕ) : M n (j • x) = j • M n x := by
  simp only [M,nsmul_eq_mul]
  ring

theorem M_mirror (n : ℕ) (hx : conj x = x) : root n * conj (M n x) = M n x := by
  have hu : root n * conj (root n) = 1 := by
    rw [mul_conj,normSq_eq_norm_sq,root,cis_norm,one_pow,ofReal_one]
  rw [M,map_div₀,map_add,map_mul,hx,map_ofNat]
  linear_combination (x/2) * hu

theorem half_pair (ht : turns n ≤ R) (hr : mirrors ≤ R) (hx : conj x = x) :
    A R 0 x (root n*x) = (2:ℕ) • A R 0 x (M n x) := by
  have h₁ := A_turn ht 1 (conj 0) (conj x) (conj (M n x))
  rw [pow_one,A_conj hr,map_zero,mul_zero,hx,M_mirror n hx] at h₁
  have h₂ := split_edge R 0 (b := x) (c := root n*x) (d := M n x) (by simp [M,det]; ring)
  rw [h₂,A_swap R 0 (root n*x) (M n x),h₁,neg_neg,two_smul]

theorem half_square_signed (hm : dihedral Γ n ≤ R) (hn : 0 < n) (he : Even n)
    (hx : x ∈ Γ) (hu : root n*x ∈ Γ) (hc : conj x = x) (j : ℕ) :
    dilate R x (M n x) j = j^2 • A R 0 x (M n x) := by
  have hm' : moves Γ n ≤ R := le_trans le_sup_left hm
  have hr : mirrors ≤ R := le_trans le_sup_right hm
  apply dilate_square_half hm' hn he hx
  · rw [M_twice]
    exact Γ.add_mem hx hu
  · rw [M_twice,B_add_right (moves_trans hm') hx hx,B_self,zero_add,
      B_two_A hm' hn he hx hu,half_pair (moves_turns hm') hr hc,← mul_nsmul]

theorem det_sector (n : ℕ) (x : ℂ) : det x (root n*x) = normSq x * (root n).im := by
  simp only [det,normSq_apply,mul_re,mul_im]
  ring

theorem det_half (n : ℕ) (x : ℂ) : det x (M n x) = normSq x * (root n).im / 2 := by
  simp only [M,det,normSq_apply,mul_re,mul_im,add_re,add_im,div_ofNat_re,div_ofNat_im]
  ring

theorem piece_zero (R : AddSubgroup Fn) : piece R (tri 0 0 0) = 0 := by
  rw [piece,← map_zero (project R)]
  apply project_off
  apply (Off.vertical 0).mono
  intro z hz
  have h : z ≠ 0 := fun he => hz (congrArg re he)
  simp [chi,tri,h]

theorem dilate_piece (R : AddSubgroup Fn) (hd : 0 < det x y) (j : ℕ) :
    dilate R x y j = piece R (tri 0 (j • x) (j • y)) := by
  by_cases hj : j = 0
  · subst j
    rw [dilate_zero,zero_smul,zero_smul,piece_zero]
  apply A_pos
  rw [sub_zero,sub_zero,nsmul_eq_mul,nsmul_eq_mul,det_mul]
  exact mul_pos (normSq_pos.mpr (by exact_mod_cast hj)) hd

/-- Full sectors require rotations and translations only. -/
theorem radius (hn : 3 ≤ n) (he : Even n) (hx : x ∈ Γ) (hu : root n*x ∈ Γ) (h : x ≠ 0) (j : ℕ) :
    piece (moves Γ n) (W n (j • x)) = j^2 • piece (moves Γ n) (W n x) := by
  have hd : 0 < det x (root n*x) := by
    rw [det_sector]
    exact mul_pos (normSq_pos.mpr h) (sec_root_im_pos hn)
  have hs := dilate_square (R := moves Γ n) le_rfl (by omega) he hx hu j
  rw [dilate_piece _ hd,A_pos _ (by simpa using hd : 0 < det (x-0) (root n*x-0))] at hs
  simpa only [W,nsmul_eq_mul,mul_left_comm (root n) (j:ℂ)] using hs

/-- The integer-radius half-sector identity, for actual closed triangles
modulo finite unions of lines and integer combinations of motion differences. -/
theorem half_radius (hn : 3 ≤ n) (he : Even n) {h : ℝ} (hh : 0 < h)
    (hx : (h:ℂ) ∈ Γ) (hu : root n*(h:ℂ) ∈ Γ) (j : ℕ) :
    piece (dihedral Γ n) (halfW n (j • (h:ℂ))) =
      j^2 • piece (dihedral Γ n) (halfW n h) := by
  have hd : 0 < det (h:ℂ) (M n h) := by
    rw [det_half]
    exact half_pos (mul_pos (normSq_pos.mpr (ofReal_ne_zero.mpr hh.ne')) (sec_root_im_pos hn))
  have hs := half_square_signed (R := dihedral Γ n) le_rfl (by omega) he hx hu (conj_ofReal h) j
  rw [dilate_piece _ hd,A_pos _ (by simpa using hd : 0 < det ((h:ℂ)-0) (M n h-0))] at hs
  rw [halfW,M_nsmul]
  exact hs

end Poly.Signed
