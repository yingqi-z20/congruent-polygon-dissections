module

public import Poly.HexPlanePairArithmetic

@[expose] public section

/-! Three projection equations for two labelled tiles. -/

noncomputable section
namespace Poly.HexPair
open HexArrows

variable {p x y : ℕ} {U V : ℝ}

theorem three_ne (hp : p.Prime) (h : 3 < p) (x : ℕ) : p ≠ 3*x :=
  fun e => (hp.dvd_iff_eq (by decide : 3 ≠ 1)).mp ⟨x,e⟩ |>.symm |>.not_lt h

theorem two_ne (hp : p.Prime) (h : 3 < p) (x : ℕ) : p ≠ 2*x := by
  intro e
  have := (hp.dvd_iff_eq (by decide : 2 ≠ 1)).mp ⟨x,e⟩
  omega

theorem not_equal (hp : p.Prime) (h : 3 < p) (eq : (p:ℝ)*(U+V) = 3)
    (one : (x:ℝ)*U + y*V = 1) : x ≠ y := by
  rintro rfl
  apply three_ne hp h x
  apply Nat.cast_injective (R := ℝ)
  push_cast
  linear_combination x * eq - p * one

structure Law (p : ℕ) where
  U : ℝ
  V : ℝ
  x : Axis → ℕ
  y : Axis → ℕ
  sumX : ∑ i, x i = p
  sumY : ∑ i, y i = p
  sep : ∀ i, x i + y i ≤ p
  one : ∀ i, x i*U + y i*V = 1
  total : (p:ℝ)*(U+V) = 3

namespace Law

variable (L : Law p) (hp : p.Prime) (h : 3 < p)

def flip : Law p where
  U := L.V
  V := L.U
  x := L.y
  y := L.x
  sumX := L.sumY
  sumY := L.sumX
  sep i := by rw [add_comm]; exact L.sep i
  one i := by rw [add_comm]; exact L.one i
  total := by rw [add_comm]; exact L.total

include hp h in
theorem lt (i : Axis) : L.x i < p := by
  have sep := L.sep i
  by_contra! hge
  have hx : L.x i = p := by omega
  have hy : L.y i = 0 := by omega
  have hu := L.one i
  rw [hx,hy,Nat.cast_zero,zero_mul,add_zero] at hu
  obtain ⟨j,hj⟩ := (show ∀ i : Axis, ∃ j : Axis, i ≠ j by decide) i
  have hxj : L.x j = 0 := by
    have hle : L.x i + L.x j ≤ ∑ l, L.x l := by
      rw [← Finset.sum_pair hj]
      exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    rw [L.sumX,hx] at hle
    omega
  have hv := L.one j
  rw [hxj,Nat.cast_zero,zero_mul,zero_add] at hv
  apply two_ne hp h (L.y j)
  apply Nat.cast_injective (R := ℝ)
  push_cast
  linear_combination (L.y j : ℝ) * (L.total - hu) - (p:ℝ) * hv

include hp h in
theorem bad : ¬ Good p L.U := by
  intro gu
  have ez (i : Axis) : L.y i = 0 := by
    have gy : Good p (L.y i * (L.U+L.V)) := by
      rw [mul_add,show (L.y i:ℝ)*L.V = 1 - L.x i*L.U from by linarith [L.one i]]
      exact (gu.scale _).add hp ((Good.one hp).sub hp (gu.scale _))
    have e := gy.count_dvd hp h L.total
    by_contra hz
    exact (L.flip.lt hp h i).not_ge (Nat.le_of_dvd (Nat.pos_of_ne_zero hz) e)
  have := L.sumY
  simp [ez,hp.ne_zero.symm] at this

private theorem diff_cancel {p a b : ℕ} (hp : p.Prime) (ha : a < p) (hb : b < p)
    (he : a ≠ b) (x : ℝ) (h : Good p (a*x - b*x)) : Good p x := by
  rcases lt_or_gt_of_ne he with hlt|hlt
  · apply Good.cancel hp (n := b-a) (fun e => hb.not_ge
      ((Nat.le_of_dvd (Nat.sub_pos_of_lt hlt) e).trans (Nat.sub_le _ _)))
    rw [Nat.cast_sub hlt.le,sub_mul]
    obtain ⟨n,hn,hg⟩ := h
    exact ⟨n,hn,by simpa only [neg_sub] using hg.neg⟩
  · apply Good.cancel hp (n := a-b) (fun e => ha.not_ge
      ((Nat.le_of_dvd (Nat.sub_pos_of_lt hlt) e).trans (Nat.sub_le _ _)))
    rwa [Nat.cast_sub hlt.le,sub_mul]

include hp h in
theorem scaled : Good p (p*L.U) := by
  apply diff_cancel hp (L.lt hp h 0) (L.flip.lt hp h 0)
    (not_equal hp h L.total (L.one 0))
  change Good p ((L.x 0:ℝ)*(p*L.U) - L.y 0*(p*L.U))
  rw [show (L.x 0:ℝ)*(p*L.U) - L.y 0*(p*L.U) = p*1 - (L.y 0:ℝ)*(3*1) by
    linear_combination (p:ℝ) * L.one 0 - (L.y 0:ℝ) * L.total]
  exact ((Good.one hp).scale p).sub hp (by
    simpa only [Nat.cast_ofNat] using (((Good.one hp).scale 3).scale (L.y 0)))

end Law
end Poly.HexPair
