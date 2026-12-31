module

public import Poly.DiameterTable

@[expose] public section

/-! Applying a valuation to all dihedral transforms of a signed dissection.
The first moment of one edge excludes an equal number of signs. -/

noncomputable section
namespace Poly.Diam.Table
open Hepta Set Complex Common

variable {n k : ℕ} (S : Table n k) {V : Set ℂ → ℂ}

include S in
theorem kpos : 0 < k := by
  obtain ⟨i, _⟩ := S.D.covered
    (subset_convexHull ℝ (crown n 1) (show (1 : ℂ) ∈ crown n 1 from rfl))
  exact Nat.zero_lt_of_lt i.isLt

include S in
theorem body (hn : 0 < n) : Body (frame n 1) := by
  let i : Fin k := ⟨0, S.kpos⟩
  exact ⟨convex_convexHull .., (crown_finite hn).isClosed_convexHull _,
    (S.D.part_thick i).mono (interior_mono (S.D.sub i))⟩

def mix (x y : ℂ) := ∑ i, if S.sign i then y else x

theorem mix_same (x : ℂ) : S.mix x x = k * x := by
  simp [mix, nsmul_eq_mul]

theorem mix_opposite (x : ℂ) : S.mix x (-x) = S.mix 1 (-1) * x := by
  rw [mix, mix, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  split <;> simp

theorem mix_add (x y : ℂ) : S.mix x y + S.mix y x = k * (x+y) := by
  rw [← S.mix_same, mix, mix, mix, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  split <;> simp [add_comm]

theorem value (hn : 0 < n) (hV : Stable V) :
    S.mix (avg n V S.Q) (avg n V (opposite S.Q)) = (2*n:ℂ) * V (frame n 1) := by
  have hpiece (i) :
      avg n V (S.D.part i) = if S.sign i then avg n V (opposite S.Q) else avg n V S.Q := by
    obtain ⟨a, t, ht, he⟩ := S.place i
    have hp : Region (signed (S.sign i) S.Q) := by
      unfold signed
      split
      · exact region_opp S.shape
      · exact S.shape
    rw [he, avg_shift hn hV (hp.image _) ht, avg_motion hn, signed]
    split <;> rfl
  have houter (a : Bool × Fin n) :
      (∑ i, V (sym n a '' S.D.part i)) = V (frame n 1) := by
    rw [hV.add (S.D.tiling.image (sym n a)) (fun i => (S.D.region i).image _), sym_frame hn]
  unfold mix
  simp_rw [← hpiece]
  unfold avg
  rw [Finset.sum_comm]
  simp [houter, nsmul_eq_mul]

theorem unbalanced (hn : 5 ≤ n) (ho : Odd n) : S.mix 1 (-1) ≠ 0 := by
  have hr : root n - 1 ≠ 0 := sub_ne_zero.mpr ((root_primitive ho.pos).ne_one (by omega))
  have h := S.value ho.pos (moment_stable hr)
  rw [moment_frame hn ho (S.body ho.pos), ← avg_opp] at h
  have he : avg n (fun T => ev (root n - 1) id (opposite T)) S.Q =
      -avg n (ev (root n - 1) id) S.Q := by simp [avg, moment_opp]
  rw [he, mix_opposite] at h
  intro e
  rw [e, zero_mul] at h
  exact mul_ne_zero (mul_ne_zero two_ne_zero (Nat.cast_ne_zero.mpr ho.pos.ne')) hr h.symm

theorem avg_zero (hn : 5 ≤ n) (ho : Odd n) (hV : Stable V)
    (hp : V (frame n 1) = 0) (hm : V (opposite (frame n 1)) = 0) : avg n V S.Q = 0 := by
  have h := S.value ho.pos hV
  have h' := S.value ho.pos (stable_opp hV)
  simp only [avg_opp, opposite_opposite, hm, mul_zero] at h'
  rw [hp, mul_zero] at h
  have hsum := S.mix_add (avg n V S.Q) (avg n V (opposite S.Q))
  rw [h, h', zero_add] at hsum
  have he := (mul_eq_zero.mp hsum.symm).resolve_left (Nat.cast_ne_zero.mpr S.kpos.ne')
  rw [add_eq_zero_iff_neg_eq.mp he |>.symm, mix_opposite] at h
  exact (mul_eq_zero.mp h).resolve_left (S.unbalanced hn ho)

theorem area_eq (hn : 5 ≤ n) (ho : Odd n) :
    avg n (totalArea (root n - 1)) S.Q / (2*n:ℂ) =
      (2*n:ℂ) / k * (root n - (root n)⁻¹) := by
  have hr : root n - 1 ≠ 0 := sub_ne_zero.mpr ((root_primitive ho.pos).ne_one (by omega))
  have h := S.value ho.pos (totalArea_stable hr)
  rw [← avg_opp] at h
  simp only [totalArea_opp, mix_same, totalArea_frame hn ho (S.body ho.pos)] at h
  have hk : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr S.kpos.ne'
  have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr ho.pos.ne'
  rw [div_mul_eq_mul_div, div_eq_div_iff (mul_ne_zero two_ne_zero hn') hk]
  linear_combination h

end Poly.Diam.Table
