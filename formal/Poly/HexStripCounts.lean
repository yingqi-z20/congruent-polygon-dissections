module

public import Poly.HexStripDirections
public import Poly.HexStripRecurrence

@[expose] public section

/-! Direction counts determined by the projected areas. We keep both
orientations of a copy, including in the perpendicular case where their
trace lengths coincide. -/

noncomputable section
namespace Poly.HexStrip

variable {n k m : ℕ} [NeZero n]

namespace Rows
variable (R : Rows n k m)

/-- The number of strips swept in direction i. -/
def pop (i : Fin n) : ℕ := (Finset.univ.filter (fun s => R.axis s = i)).card

def copies (i : Fin n) (b : Bool) : ℕ :=
  (Finset.univ.filter (fun s => R.axis s = i ∧ R.flip s = b)).card

def signed (i : Fin n) : ℤ := (R.copies i false : ℤ) - R.copies i true

private theorem card_eq_sum (p : Fin k → Prop) [DecidablePred p] :
    (∑ s, if p s then 1 else 0) = (Finset.univ.filter p).card := by simp

theorem pop_split (i : Fin n) : R.pop i = R.copies i false + R.copies i true := by
  unfold pop copies
  simp only [← card_eq_sum]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro s _
  cases h : R.flip s <;> simp

theorem sum_pop : ∑ i, R.pop i = k := by
  unfold pop
  simp only [← card_eq_sum]
  rw [Finset.sum_comm]
  simp

theorem area_split (i j : Fin n) :
    R.partArea i j = R.w * (R.copies i false * R.span (j-i) +
      R.copies i true * R.span (-(j-i))) := by
  unfold partArea copies
  simp only [← Finset.sum_boole,Finset.sum_mul,← Finset.sum_add_distrib,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s _
  by_cases h : R.axis s = i
  · cases e : R.flip s <;> simp [h,R.amount_eq,e]
  · simp [h]

private def total (r : Fin n) : ℝ := R.w * (R.span r + R.span (-r))
private def diff (r : Fin n) : ℝ := R.w * (R.span r - R.span (-r))

private theorem offset_area {r : Fin n} (hr : r ≠ 0) (i : Fin n) :
    R.total r * ((R.pop i : ℝ) + R.pop (i+r)) +
      R.diff r * ((R.signed i : ℝ) - R.signed (i+r)) = 2 := by
  have e := R.pair_area (i := i) (j := i+r) (by simpa using hr)
  rw [R.area_split,R.area_split,add_sub_cancel_left,show i-(i+r) = -r by abel,neg_neg] at e
  rw [total,diff,R.pop_split,R.pop_split,signed,signed]
  push_cast
  linear_combination 2 * e

private theorem total_eq {r : Fin n} (hr : r ≠ 0) : (k:ℝ) * R.total r = n := by
  have he := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => R.offset_area hr i)
  have h₁ : ∑ i, (R.pop i : ℝ) = k := by exact_mod_cast R.sum_pop
  have h₂ : ∑ i, (R.pop (i+r) : ℝ) = k :=
    (Equiv.sum_comp (Equiv.addRight r) (fun i => (R.pop i : ℝ))).trans h₁
  have h₃ : ∑ i, (R.signed (i+r) : ℝ) = ∑ i, (R.signed i : ℝ) :=
    Equiv.sum_comp (Equiv.addRight r) (fun i => (R.signed i : ℝ))
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Finset.sum_add_distrib,
    ← Finset.mul_sum,← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_sub_distrib,h₁,h₂,h₃] at he
  linarith

def counts : Counts n k where
  x := R.pop
  d := R.signed
  balance := by
    intro r hr
    refine ⟨(k:ℝ)*R.diff r, fun i => ?_⟩
    rw [← R.total_eq hr]
    linear_combination (k:ℝ) * R.offset_area hr i

theorem perp_total {r : Fin n} (hr : r ≠ 0) (hs : -r = r) :
    2*k*R.w*R.span r = n := by
  have h := R.total_eq hr
  rw [total,hs] at h
  linarith

theorem span_total {r t : Fin n} (hr : r ≠ 0) (ht : t ≠ 0) (hs : -t = t) :
    R.span r + R.span (-r) = 2 * R.span t := by
  have h := (R.total_eq hr).trans (R.total_eq ht).symm
  rw [total,total,hs] at h
  have hk : (k:ℝ) ≠ 0 := (Nat.cast_pos.mpr R.hk).ne'
  rw [two_mul]
  exact mul_left_cancel₀ R.wpos.ne' (mul_left_cancel₀ hk h)

theorem perp_pop {r : Fin n} (hr : r ≠ 0) (hs : -r = r) (i : Fin n) :
    n * (R.pop i + R.pop (i+r)) = 2*k := by
  have e := R.offset_area hr i
  rw [diff,hs,sub_self,mul_zero,zero_mul,add_zero] at e
  apply Nat.cast_injective (R := ℝ)
  push_cast
  rw [← R.total_eq hr,mul_assoc,e,mul_comm]

end Rows

namespace StripDissection

omit [NeZero n] in
theorem odd_axes_iff (hn : 5 ≤ n) (ho : Odd n) (hk : 0 < k) :
    StripDissection (2*n) k ↔ n ∣ k := by
  refine ⟨?_,odd_axes (by omega) ho hk⟩
  rintro ⟨D,⟨S⟩⟩
  let : NeZero n := ⟨by omega⟩
  exact (S.rows D (by omega)).counts.dvd hn

end StripDissection
end Poly.HexStrip
