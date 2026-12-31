module

public import Poly.HexStripGrid

@[expose] public section

/-! Integer congruences when the octagon piece count is 4 modulo 8.
Only one factor 2 occurs in the two coprime grid lengths together. -/

noncomputable section
namespace Poly.HexStrip.Rows
open Set Hepta

variable {k m : ℕ} {R : Rows 4 k m} {D : R.PerpData}

namespace PerpData
variable (D : R.PerpData)

theorem residue (h : ¬ 8 ∣ k) : D.H * D.L * D.g^2 % 4 = 2 := by
  have h₄ := R.octagon_four
  have e := D.k_eq
  omega

theorem g_odd (h : ¬ 8 ∣ k) : Odd D.g := by
  by_contra ho
  obtain ⟨u,hu⟩ := Nat.not_odd_iff_even.mp ho
  apply h
  exact ⟨D.H * D.L * u^2, D.k_eq.trans (by rw [hu]; ring)⟩

private theorem mul2 {a b : ℕ} (h : a % 4 = 2) (hb : Odd b) : (a*b) % 4 = 2 := by
  rw [Nat.mul_mod,h,Nat.odd_iff] at *
  omega

theorem factor_mod (h : ¬ 8 ∣ k) : D.H * D.L % 4 = 2 := by
  have ho := Nat.odd_iff.mp (D.g_odd h)
  have e : D.g^2 % 4 = 1 := by
    rw [pow_two,Nat.mul_mod]
    rcases (show D.g % 4 = 1 ∨ D.g % 4 = 3 by omega) with hh|hh <;> rw [hh]
  have he := D.residue h
  rwa [Nat.mul_mod,e,mul_one,Nat.mod_mod] at he

theorem M_mod (h : ¬ 8 ∣ k) : D.M % 4 = 2 := by
  rw [D.side_eq]; exact mul2 (D.factor_mod h) (D.g_odd h)

theorem branches (h : ¬ 8 ∣ k) :
    (Odd D.H ∧ D.L % 4 = 2) ∨ (D.H % 4 = 2 ∧ Odd D.L) := by
  have e := D.factor_mod h
  rw [Nat.mul_mod] at e
  rw [Nat.odd_iff,Nat.odd_iff]
  have : D.H % 4 < 4 := Nat.mod_lt _ (by decide)
  interval_cases hH : D.H % 4 <;> omega

include D in
theorem even_pop (h : ¬ 8 ∣ k) (i : Dir) : Even (R.pop i) := by
  have e := D.divides i
  rw [D.f_eq] at e
  have t := D.factor_mod h
  exact even_iff_two_dvd.mpr (dvd_trans (show 2 ∣ D.H * D.L by omega) e)

include D in
theorem even_signed (h : ¬ 8 ∣ k) (i : Dir) : Even (R.signed i) := by
  have e := D.even_pop h i
  rw [R.pop_split,Nat.even_iff] at e
  rw [signed,Int.even_iff]
  omega

end PerpData

namespace Lattice
variable (B : Lattice D)

private theorem raw (i : Dir) :
    ((R.copies i false:ℤ) * B.total 1 + R.copies i true * (B.total 3:ℤ)) +
    ((R.copies (i+1) false:ℤ) * B.total 3 + R.copies (i+1) true * (B.total 1:ℤ)) =
      (R.pop i + R.pop (i+2):ℤ) * D.L := by
  have h := (R.pair_area (i := i) (j := i+1) (by simp)).trans
    (R.pair_area (i := i) (j := i+2) (by simp [show (2:Dir) ≠ 0 by decide])).symm
  simp only [R.area_split,add_sub_cancel_left,
    show i-(i+1) = (3:Dir) by exact (show ∀ i : Dir, i-(i+1) = 3 by decide) i,
    show i-(i+2) = (2:Dir) by exact (show ∀ i : Dir, i-(i+2) = 2 by decide) i,
    show -(1:Dir) = 3 by decide,show -(3:Dir) = 1 by decide,show -(2:Dir) = 2 by decide,
    ← mul_add] at h
  have he := mul_left_cancel₀ R.wpos.ne' h
  apply Int.cast_injective (α := ℝ)
  rw [R.pop_split,R.pop_split]
  push_cast
  rw [← B.total_eq,← B.total_eq,← D.trace_eq]
  linear_combination (D.M:ℝ) * he

theorem adjacent (i : Dir) :
    ((B.total 1:ℤ)-D.L)*(R.signed i-R.signed (i+1)) =
      (D.L:ℤ) * (((D.H*D.L*D.g^2:ℕ):ℤ) - R.pop i - R.pop (i+1)) := by
  have he : (B.total 1:ℤ) + B.total 3 = 2*D.L := by exact_mod_cast B.adj
  have h := B.raw i
  rw [← D.pop_pair i,R.pop_split,R.pop_split,R.pop_split,signed,signed]
  rw [R.pop_split,R.pop_split] at h
  push_cast at h ⊢
  linear_combination h - ((R.copies i true:ℤ) + (R.copies (i+1) false:ℤ)) * he

theorem opposite :
    ((B.total 1:ℤ)-D.L)*(R.signed 0-R.signed 2) =
      (D.L:ℤ) * (((D.H*D.L*D.g^2:ℕ):ℤ) - 2 * R.pop 1) := by
  have h := B.adjacent 0
  have h' := B.adjacent 1
  have e : (R.pop 0:ℤ) + R.pop 2 = ((D.H*D.L*D.g^2:ℕ):ℤ) := by
    exact_mod_cast D.pop_pair 0
  rw [zero_add] at h
  rw [show (1:Dir)+1 = 2 by decide] at h'
  linear_combination h + h' - (D.L:ℤ) * e

theorem parity_rule (h : ¬ 8 ∣ k) :
    ∃ a b : ℤ, Odd b ∧ ((B.total 1:ℤ)-D.L)*a = D.L*b := by
  obtain ⟨a,ha⟩ := (D.even_signed h 0).sub (D.even_signed h 2)
  have hp := D.residue h
  have he := Nat.even_iff.mp (D.even_pop h 1)
  let t : ℤ := ((D.H*D.L*D.g^2:ℕ):ℤ) - 2 * R.pop 1
  have ht : t % 4 = 2 := by unfold t; omega
  refine ⟨a,t/2,Int.odd_iff.mpr (by omega),?_⟩
  have hz : t = t/2 + t/2 := by omega
  have eq := B.opposite
  rw [ha,show (((D.H*D.L*D.g^2:ℕ):ℤ) - 2 * R.pop 1) = t from rfl,hz] at eq
  apply mul_left_cancel₀ (show (2:ℤ) ≠ 0 by decide)
  linear_combination eq

end Lattice
end Poly.HexStrip.Rows
