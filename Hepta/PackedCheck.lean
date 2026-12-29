module
public import Hepta.PackedDigits

@[expose] public section
namespace Hepta.Offset.Dual.Packed
open Q42 Petal Arc

set_option maxHeartbeats 2000000

def difference (v : ℕ × ℕ) : ℤ := (v.1:ℤ) - v.2

theorem gap_eq (a b : ℕ) : (gap a b:ℤ) = |(a:ℤ)-b| := by
  unfold gap
  rcases le_total (a:ℤ) b with h|h
  · rw [abs_of_nonpos (sub_nonpos.mpr h)]; omega
  rw [abs_of_nonneg (sub_nonneg.mpr h)]; omega

theorem val_ok (n : ℕ) (r : Row)
    (ha : (digit n 0:ℤ) = r.a + half)
    (hc : (digit n 3:ℤ) = r.c + half)
    (hx : (digit n 6:ℤ) = r.x + half)
    (hy : (digit n 9:ℤ) = r.y + half)
    (he : (digit n 12:ℤ) = r.e + half) :
    difference (val n) = r.floor := by
  simp only [digit,mul_zero,Nat.shiftRight_zero] at ha
  change ((n % base:ℕ):ℤ) = _ at ha
  conv_lhs =>
    change difference (100*(n%base),100*half +
      25*gap (2*digit n 3+half) (2*digit n 12+digit n 6) +
      29*gap (2*digit n 3+2*digit n 12+digit n 6) (5*half) +
      100*gap (digit n 6) half + yPenalty*gap (digit n 9) half)
  simp only [difference,Row.floor,yPenalty,Int.natCast_add,Int.natCast_mul,
    Nat.cast_ofNat,gap_eq,ha,hc,hx,hy,he]
  ring_nf

theorem cut_digit (n i j : ℕ) : digit (n >>> (112*i)) j = digit n (i+j) := by
  rw [digit,digit,Nat.left_distrib,Nat.shiftRight_add]

theorem test_ok (l m r : ℕ × ℕ) (hl : l.2<l.1) (hr : r.2<r.1)
    (hm : (m.2-m.1)*(m.2-m.1) < 4*(l.1-l.2)*(r.1-r.2)) :
    Quad.test (difference l) (difference m) (difference r) := by
  rw [Quad.test,decide_eq_true_eq]
  unfold difference
  refine ⟨by omega,by omega,?_⟩
  rcases le_total m.2 m.1 with h|h
  · left; omega
  right
  have hn : (((m.2-m.1:ℕ):ℤ))*((m.2-m.1:ℕ):ℤ) <
      4*((l.1-l.2:ℕ):ℤ)*((r.1-r.2:ℕ):ℤ) := by exact_mod_cast hm
  rw [Int.natCast_sub h,Int.natCast_sub hl.le,Int.natCast_sub hr.le] at hn
  rw [← neg_sub (m.2:ℤ) (m.1:ℤ),neg_mul_neg]
  exact hn

theorem kernel_check (q : Quad) (p : Cell) (he : p.n = quad q)
    (hh : ∀ a ∈ grid q, |a| ≤ (p.m:ℤ)) (hc : check p) : q.pass := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at hc
  obtain ⟨⟨⟨bound,l⟩,r⟩,m⟩ := hc
  have hs : Small (grid q) := by
    intro a ha
    exact (hh a ha).trans_lt (by have := double_half; omega)
  let n := (p.n+shift).toNat
  have h (i j : ℕ) (hi : i+j<15) :
      (digit (n >>> (112*i)) j:ℤ) = (grid q).getD (i+j) 0 + half := by
    rw [cut_digit]
    unfold n
    rw [he,← repr_grid]
    exact digit_repr hs hi
  have h0 := val_ok (n >>> (112*0)) q.l (h 0 0 (by decide)) (h 0 3 (by decide))
    (h 0 6 (by decide)) (h 0 9 (by decide)) (h 0 12 (by decide))
  have h1 := val_ok (n >>> (112*1)) q.m (h 1 0 (by decide)) (h 1 3 (by decide))
    (h 1 6 (by decide)) (h 1 9 (by decide)) (h 1 12 (by decide))
  have h2 := val_ok (n >>> (112*2)) q.r (h 2 0 (by decide)) (h 2 3 (by decide))
    (h 2 6 (by decide)) (h 2 9 (by decide)) (h 2 12 (by decide))
  rw [mul_zero,Nat.shiftRight_zero] at h0
  rw [Quad.pass,← h0,← h1,← h2]
  exact test_ok _ _ _ l r m

end Hepta.Offset.Dual.Packed
