module

public import Existence.Nine.Group
public import Poly.WindingEdge
public import Poly.Winding

/-! # Symmetrized endpoint records

For an edge `A → B` parallel to a class direction `dirv e j`, the signed sum
of the winding edge terms over the 18 images `gf h A → gf h B` depends only on
the two normalized endpoints `U^{-j} A` and `U^{-j} B`:

  `∑ h, sgn h * edge y (gf h A) (gf h B) = Gf e (U^{-j} A) y - Gf e (U^{-j} B) y`.

Moreover `Gf e (conj x) = - Gf e x`, so each endpoint can be filed under a
canonical representative of `{x, conj x}`. -/

@[expose] public section
noncomputable section

namespace Existence.Nine
open Poly.Winding DihedralGroup Complex

/-- Class directions: `U^k` (lines parallel to `U^k`) or `I * U^k`
(lines perpendicular to `U^k`). -/
def dirv (e : Bool) (k : ℕ) : ℂ := (if e then I else 1) * U ^ k

theorem dirv_ne (e : Bool) (k : ℕ) : dirv e k ≠ 0 := by
  unfold dirv
  refine mul_ne_zero ?_ (pow_ne_zero _ U_ne_zero)
  cases e <;> simp [I_ne_zero]

/-- Symmetrized endpoint function. -/
def Gf (e : Bool) (x y : ℂ) : ℤ :=
  ∑ k : ZMod 9, (weight y (dirv e k.val) (U ^ k.val * x) -
    weight y (dirv e k.val) (U ^ k.val * (starRingEnd ℂ) x))

theorem Gf_conj (e : Bool) (x y : ℂ) : Gf e ((starRingEnd ℂ) x) y = -Gf e x y := by
  simp only [Gf, conj_conj, ← Finset.sum_neg_distrib, neg_sub]

theorem Gf_real {e : Bool} {x : ℂ} (h : (starRingEnd ℂ) x = x) (y : ℂ) : Gf e x y = 0 := by
  have := Gf_conj e x y
  rw [h] at this
  omega

/-- An edge term only sees the line direction. -/
theorem edge_dir {a b d : ℂ} {s : ℝ} (hs : s ≠ 0) (hd : d ≠ 0) (h : b - a = s * d) (y : ℂ) :
    edge y a b = weight y d a - weight y d b := by
  unfold edge
  have hsd : (s : ℂ) * d ≠ 0 := mul_ne_zero (ofReal_ne_zero.mpr hs) hd
  have hdet : det ((s : ℂ) * d) d = 0 := by
    simp only [det, mul_re, mul_im, ofReal_re, ofReal_im]; ring
  rw [h, weight_parallel hsd hd hdet y a, weight_parallel hsd hd hdet y b]

theorem dirv_rot (e : Bool) (j m : ZMod 9) :
    U ^ m.val * dirv e j.val = dirv e (j + m).val := by
  unfold dirv; rw [U_pow_val_add]; ring

theorem conj_dirv (e : Bool) (j : ZMod 9) :
    (starRingEnd ℂ) (dirv e j.val) = ((if e then -1 else 1 : ℝ) : ℂ) * dirv e (-j).val := by
  unfold dirv
  rw [map_mul, conj_U_pow_val]
  cases e <;> simp

theorem sym_edge_norm (e : Bool) (j : ZMod 9) (nA nB : ℂ) (t : ℝ)
    (hAB : U ^ j.val * nB - U ^ j.val * nA = t * dirv e j.val) (y : ℂ) :
    ∑ h : H, sgn h * edge y (gf h (U ^ j.val * nA)) (gf h (U ^ j.val * nB)) =
      Gf e nA y - Gf e nB y := by
  by_cases ht : t = 0
  · have hB : nB = nA := by
      rw [ht, ofReal_zero, zero_mul, sub_eq_zero] at hAB
      exact mul_left_cancel₀ (pow_ne_zero _ U_ne_zero) hAB
    subst hB
    simp [edge]
  rw [sum_H]
  -- rotations
  have hrot : ∀ m : ZMod 9, sgn (r m) * edge y (gf (r m) (U ^ j.val * nA)) (gf (r m) (U ^ j.val * nB)) =
      weight y (dirv e (j + m).val) (U ^ (j + m).val * nA) -
        weight y (dirv e (j + m).val) (U ^ (j + m).val * nB) := by
    intro m
    have hd : gf (r m) (U ^ j.val * nB) - gf (r m) (U ^ j.val * nA) =
        (t : ℂ) * dirv e (j + m).val := by
      simp only [gf]
      rw [← mul_sub, hAB, ← dirv_rot]; ring
    rw [sgn, one_mul, edge_dir ht (dirv_ne _ _) hd]
    simp only [gf]
    rw [← mul_assoc, ← mul_assoc, ← U_pow_val_add, add_comm m j]
  -- reflections
  have href : ∀ m : ZMod 9, sgn (sr m) * edge y (gf (sr m) (U ^ j.val * nA)) (gf (sr m) (U ^ j.val * nB)) =
      -(weight y (dirv e (-m - j).val) (U ^ (-m - j).val * (starRingEnd ℂ) nA) -
        weight y (dirv e (-m - j).val) (U ^ (-m - j).val * (starRingEnd ℂ) nB)) := by
    intro m
    have hs : ((if e then -1 else 1 : ℝ) * t) ≠ 0 := by
      cases e <;> simp [ht]
    have hd : gf (sr m) (U ^ j.val * nB) - gf (sr m) (U ^ j.val * nA) =
        (((if e then -1 else 1 : ℝ) * t : ℝ) : ℂ) * dirv e (-m - j).val := by
      simp only [gf]
      rw [← mul_sub, ← map_sub, hAB, map_mul, conj_ofReal, conj_dirv]
      unfold dirv
      rw [sub_eq_add_neg (-m) j, U_pow_val_add]
      cases e <;> simp <;> ring
    rw [sgn, edge_dir hs (dirv_ne _ _) hd]
    simp only [gf]
    rw [map_mul, map_mul, conj_U_pow_val, ← mul_assoc, ← mul_assoc,
      ← U_pow_val_add, ← sub_eq_add_neg]
    ring
  rw [Finset.sum_congr rfl (fun m _ => hrot m), Finset.sum_congr rfl (fun m _ => href m)]
  -- reindex
  have e1 : ∑ m : ZMod 9, (weight y (dirv e (j + m).val) (U ^ (j + m).val * nA) -
      weight y (dirv e (j + m).val) (U ^ (j + m).val * nB)) =
      ∑ k : ZMod 9, (weight y (dirv e k.val) (U ^ k.val * nA) -
        weight y (dirv e k.val) (U ^ k.val * nB)) :=
    Fintype.sum_equiv (Equiv.addLeft j) _ _ (fun _ => rfl)
  have e2 : ∑ m : ZMod 9, -(weight y (dirv e (-m - j).val) (U ^ (-m - j).val * (starRingEnd ℂ) nA) -
      weight y (dirv e (-m - j).val) (U ^ (-m - j).val * (starRingEnd ℂ) nB)) =
      ∑ k : ZMod 9, -(weight y (dirv e k.val) (U ^ k.val * (starRingEnd ℂ) nA) -
        weight y (dirv e k.val) (U ^ k.val * (starRingEnd ℂ) nB)) :=
    Fintype.sum_equiv ((Equiv.neg (ZMod 9)).trans (Equiv.subRight j)) _ _ (fun _ => rfl)
  rw [e1, e2, Finset.sum_neg_distrib]
  simp only [Gf, Finset.sum_sub_distrib]
  ring

/-- The form used by the certificates: endpoints are normalized by `U^{-j}`. -/
theorem sym_edge (e : Bool) (j : ZMod 9) (A B : ℂ) (t : ℝ)
    (hAB : B - A = t * dirv e j.val) (y : ℂ) :
    ∑ h : H, sgn h * edge y (gf h A) (gf h B) =
      Gf e (U ^ (-j).val * A) y - Gf e (U ^ (-j).val * B) y := by
  have hn : ∀ X : ℂ, U ^ j.val * (U ^ (-j).val * X) = X := by
    intro X
    rw [← mul_assoc, ← U_pow_val_add, add_neg_cancel, ZMod.val_zero, pow_zero, one_mul]
  have := sym_edge_norm e j (U ^ (-j).val * A) (U ^ (-j).val * B) t (by rw [hn, hn]; exact hAB) y
  rwa [hn, hn] at this

end Existence.Nine
