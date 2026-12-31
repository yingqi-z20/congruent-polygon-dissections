module

public import Poly.HexStripRowColor

@[expose] public section

/-! A second primitive for the parity of the marked coordinates.
The triangular number accounts for the sweep coordinate. This avoids
enumerating any generic slices or pairing them in geometric order. -/

noncomputable section
namespace Poly.HexStrip.Rows
variable {k m : ℕ} {R : Rows 4 k m} {D : R.PerpData}

def tri (u : ℤ) := u*(u-1)/2

private theorem tri_add (a b : ℤ) : tri (a+b) = tri a + tri b + a*b := by
  have he (t : ℤ) : tri t * 2 = t*(t-1) :=
    Int.ediv_mul_cancel (even_iff_two_dvd.mp (Int.even_mul_pred_self t))
  apply mul_right_cancel₀ (show (2:ℤ) ≠ 0 by decide)
  rw [he,add_mul _ _ (2:ℤ),add_mul (tri a),he,he]
  ring

def rest (i : Dir) (x : Vec) := x (i+1)/2 + x (i+2)/2 + x (i+3)/2

def halfWeight (i : Dir) (x : Vec) :=
  x (i+2) % 2 * (tri (x i / 2) + x i / 2 * rest i x)

theorem outer_half {M : ℕ} (h : M % 4 = 2) : outer M halfWeight = 0 := by
  have e : (M:ℤ) % 2 = 0 := by omega
  have hz (i : Dir) (t : ℕ) :
      halfWeight i (plus M t) = 0 ∧ halfWeight i (minus M t) = 0 := by
    unfold halfWeight
    constructor <;> simp only [plus,minus] <;> split_ifs <;> simp [e]
  exact Finset.sum_eq_zero fun i _ => by simp [(hz i _).1,(hz i _).2]

theorem odd_mod {a : ℤ} (h : Odd a) (b : ℤ) : a * b ≡ b [ZMOD 2] := by
  simpa only [one_mul] using (show a ≡ 1 [ZMOD 2] from Int.odd_iff.mp h).mul_right b

theorem half_move {u d e : ℤ} (hu : Even u) (he : e = 1 ∨ e = -1) :
    (u+e*d)/2 ≡ u/2 + d/2 + (if e = -1 then 1 else 0) * d [ZMOD 2] := by
  rw [Int.even_iff] at hu
  rcases he with rfl|rfl
  · norm_num [Int.modEq_iff_dvd]; omega
  · rw [Int.modEq_iff_dvd]; refine ⟨d,?_⟩; norm_num; omega

theorem half_same (i : Dir) (x : Vec) (a : ℤ) :
    rest i (move x i a) = rest i x := by
  simp only [rest,move,(show ∀ i : Dir, i+1 ≠ i by decide) i,
    (show ∀ i : Dir, i+2 ≠ i by decide) i,(show ∀ i : Dir, i+3 ≠ i by decide) i,
    ↓reduceIte,add_zero]

theorem half_cross {i j : Dir} (h : adj i j) (x : Vec) (a : ℤ) :
    rest i (move x j a) - rest i x = (x j + a)/2 - x j/2 := by
  obtain rfl|rfl : j = i+1 ∨ j = i+3 :=
    (show ∀ i j : Dir, adj i j → j = i+1 ∨ j = i+3 by decide) _ _ h
  · simp [rest,move,show (2:Dir) ≠ 1 by decide,show (3:Dir) ≠ 1 by decide]
  · simp [rest,move,show (2:Dir) ≠ 3 by decide,show (1:Dir) ≠ 3 by decide]

theorem tri_shift {u w : ℤ} (h : Odd w) (v : ℤ) :
    tri (u+w) + (u+w)*v - (tri u + u*v) ≡ u + tri w + v [ZMOD 2] := by
  rw [tri_add,show tri u + tri w + u*w + (u+w)*v - (tri u + u*v) =
    w*u + tri w + w*v by ring]
  exact ((odd_mod h u).add (Int.ModEq.refl _)).add (odd_mod h v)

theorem facing_shift {u H e : ℤ} (hh : H % 4 = 2) (he : e = 1 ∨ e = -1) (v : ℤ) :
    tri ((u+e*H)/2) + (u+e*H)/2*v - (tri (u/2) + (u/2)*v) ≡
      (if e = 1 then u else u-H)/2 + tri (H/2) + v [ZMOD 2] := by
  have h : Odd (H/2) := Int.odd_iff.mpr (by omega)
  rcases he with rfl|rfl
  · rw [one_mul,ite_eq_left rfl,show (u+H)/2 = u/2+H/2 by omega]
    exact tri_shift h v
  · rw [neg_one_mul,← sub_eq_add_neg,ite_eq_right (by decide : (-1:ℤ) ≠ 1)]
    have e := tri_shift (u := (u-H)/2) h v
    rw [show (u-H)/2+H/2 = u/2 by omega] at e
    exact (show _ ≡ _ [ZMOD 2] from (show
      tri ((u-H)/2) + (u-H)/2*v - (tri (u/2) + u/2*v) ≡
      tri (u/2) + u/2*v - (tri ((u-H)/2) + (u-H)/2*v) [ZMOD 2] by
        unfold Int.ModEq; omega)).trans e

namespace EvenData
variable (E : EvenData D)

def markSum (s : Fin k) : ℤ :=
  D.low s / 2 + rest (R.axis s) (D.pos s E.mark)

include E

theorem sweep_weight (s : Fin k) (t : ℕ) :
    halfWeight (R.axis s) (D.top s t) - halfWeight (R.axis s) (D.pos s t) ≡
      (D.pos s t (R.axis s + 2) % 2) *
        (D.low s/2 + tri ((D.H:ℤ)/2) + rest (R.axis s) (D.pos s t)) [ZMOD 2] := by
  have h : (D.H:ℤ) % 4 = 2 := by exact_mod_cast E.hH
  rw [D.top_eq,halfWeight,halfWeight,half_same,move,move,ite_eq_left rfl,
    ite_eq_right ((show ∀ i : Dir, i+2 ≠ i by decide) _),add_zero,← mul_sub,
    PerpData.low,E.fixed_axis]
  exact (facing_shift h (R.orient_cases s) _).mul_left _

theorem along (s : Fin k) :
    ∑ l, D.diff s l (halfWeight (R.axis s)) ≡
      E.markSum s + tri ((D.H:ℤ)/2) [ZMOD 2] := by
  rw [D.sum_diff,markSum]
  refine ((E.sweep_weight s 0).sub (E.sweep_weight s m)).trans ?_
  have ho := Int.odd_iff.mp (E.mark_odd s)
  have he := Int.even_iff.mp (E.mark_even_other s)
  rcases E.mark_ends with h|h
  · rw [h,Nat.sub_zero] at he
    rw [h] at ho
    rw [ho,he,h,one_mul,zero_mul,sub_zero,add_right_comm]
  · rw [h,Nat.sub_self] at he
    rw [h] at ho
    rw [ho,he,h,zero_mul,one_mul]
    unfold Int.ModEq
    omega

end EvenData
end Poly.HexStrip.Rows
