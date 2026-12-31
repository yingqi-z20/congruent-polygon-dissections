module

public import Poly.SignedRadius

@[expose] public section

/-! Equal area suffices for the signed equivalence of any two
finite integer combinations of integer-radius half sectors. -/

noncomputable section
namespace Poly.Signed
open Hepta Complex Winding

variable {Γ : AddSubgroup ℂ} {n : ℕ} {h : ℝ}
variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- The area by the two-vector determinant formula. -/
def halfArea (n : ℕ) (h : ℝ) (j : ℕ) : ℝ :=
  det (j • (h:ℂ)) (M n (j • (h:ℂ))) / 2

theorem halfArea_pos (hn : 3 ≤ n) (hh : 0 < h) : 0 < halfArea n h 1 := by
  rw [halfArea,one_smul,det_half,normSq_ofReal]
  exact half_pos (half_pos (mul_pos (mul_pos hh hh) (sec_root_im_pos hn)))

theorem halfArea_mul (n : ℕ) (h : ℝ) (j : ℕ) :
    halfArea n h j = (j:ℝ)^2 * halfArea n h 1 := by
  simp only [halfArea,one_smul,det_half,nsmul_eq_mul,map_mul,normSq_natCast]
  ring

theorem halfArea_sum (n : ℕ) (h : ℝ) (r : ι → ℕ) (c : ι → ℤ) :
    (∑ i, (c i:ℝ) * halfArea n h (r i)) =
      ((∑ i, c i * (r i:ℤ)^2 : ℤ) : ℝ) * halfArea n h 1 := by
  rw [Int.cast_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [halfArea_mul n h (r i),Int.cast_mul,Int.cast_pow,Int.cast_natCast,mul_assoc]

theorem half_sum (hn : 3 ≤ n) (he : Even n) (hh : 0 < h)
    (hx : (h:ℂ) ∈ Γ) (hu : root n*(h:ℂ) ∈ Γ) (r : ι → ℕ) (c : ι → ℤ) :
    (∑ i, c i • piece (dihedral Γ n) (halfW n (r i • (h:ℂ)))) =
      (∑ i, c i * (r i:ℤ)^2) • piece (dihedral Γ n) (halfW n h) := by
  let L := zmultiplesHom _ (piece (dihedral Γ n) (halfW n h))
  change _ = L (∑ i, c i * (r i:ℤ)^2)
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  change _ = (c i * (r i:ℤ)^2) • piece (dihedral Γ n) (halfW n h)
  rw [half_radius hn he hh hx hu,mul_zsmul,← Nat.cast_pow,natCast_zsmul]

theorem half_equal_area (hn : 3 ≤ n) (he : Even n) (hh : 0 < h)
    (hx : (h:ℂ) ∈ Γ) (hu : root n*(h:ℂ) ∈ Γ)
    (r : ι → ℕ) (c : ι → ℤ) (s : κ → ℕ) (d : κ → ℤ)
    (ha : (∑ i, (c i:ℝ) * halfArea n h (r i)) = ∑ j, (d j:ℝ) * halfArea n h (s j)) :
    (∑ i, c i • piece (dihedral Γ n) (halfW n (r i • (h:ℂ)))) =
      ∑ j, d j • piece (dihedral Γ n) (halfW n (s j • (h:ℂ))) := by
  rw [halfArea_sum,halfArea_sum] at ha
  have e := Int.cast_injective (mul_right_cancel₀ (halfArea_pos hn hh).ne' ha)
  rw [half_sum hn he hh hx hu,half_sum hn he hh hx hu,e]

end Poly.Signed
