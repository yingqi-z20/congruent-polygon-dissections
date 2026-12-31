module

public import Rounding.WallBasic

/-! Extending an affine rule from a partial domain. Filling each
unrealized pattern by zero and clipping to a box prevents a value on a
lower-dimensional piece from creating an unbounded support. -/

@[expose] public section
noncomputable section
namespace Rounding
open Set
open scoped Classical
variable {α : Type*} [Zero α] {D : Set ℂ} {f : ℂ → α}

namespace Wall

theorem strip_test (l : ℂ →ₗ[ℝ] ℝ) (K : ℝ) :
    Piecewise univ (fun x => |l x| ≤ K) := by
  let c := AffineMap.const ℝ ℂ K
  let u := l.toAffineMap
  refine ⟨{u - c, -u - c},?_⟩
  intro x _ y _ he
  have hi : 0 < l x - K ↔ 0 < l y - K := he (u-c) (by simp)
  have lo : 0 < -l x - K ↔ 0 < -l y - K := he (-u-c) (by simp)
  have e (r : ℝ) : |r| ≤ K ↔ (¬ 0 < r-K) ∧ (¬ 0 < -r-K) := by
    rw [sub_pos, sub_pos, not_lt, not_lt, abs_le, neg_le, and_comm]
  exact propext ((e _).trans ((and_congr (not_congr hi) (not_congr lo)).trans (e _).symm))

def square (K : ℝ) (x : ℂ) : Prop := |x.re| ≤ K ∧ |x.im| ≤ K

theorem square_test (K : ℝ) : Piecewise univ (square K) :=
  (strip_test Complex.reLm K).map₂ (strip_test Complex.imLm K) And

/-- Use a fixed finite truth table inside the square, and zero outside. -/
def extend (D : Set ℂ) (f : ℂ → α) (s : Finset (ℂ →ᵃ[ℝ] ℝ)) (K : ℝ) (x : ℂ) : α :=
  if square K x then table s D f 0 (pattern s x) else 0

theorem extend_piecewise (D : Set ℂ) (f : ℂ → α)
    (s : Finset (ℂ →ᵃ[ℝ] ℝ)) (K : ℝ) : Piecewise univ (extend D f s K) :=
  (square_test K).map₂ (from_pattern s (table s D f 0)) (fun p v => if p then v else 0)

theorem extend_bounded (D : Set ℂ) (f : ℂ → α)
    (s : Finset (ℂ →ᵃ[ℝ] ℝ)) (K : ℝ) :
    Bornology.IsBounded (Function.support (extend D f s K)) := by
  refine (Metric.isBounded_closedBall (x := (0 : ℂ)) (r := K+K)).subset ?_
  intro x hx
  have he : square K x := by
    by_contra hn
    exact hx (by rw [extend,ite_eq_right hn])
  rw [Metric.mem_closedBall,dist_zero_right]
  exact (Complex.norm_le_abs_re_add_abs_im x).trans (add_le_add he.1 he.2)

end Wall

theorem Piecewise.bounded_extension (h : Piecewise D f)
    (hs : Bornology.IsBounded (Function.support f ∩ D)) :
    ∃ g : ℂ → α, Piecewise univ g ∧ EqOn g f D ∧ Bornology.IsBounded (Function.support g) := by
  obtain ⟨s,hw⟩ := h
  obtain ⟨K,hK⟩ := hs.exists_norm_le
  refine ⟨Wall.extend D f s K, Wall.extend_piecewise .., ?_, Wall.extend_bounded ..⟩
  intro x hx
  rw [Wall.extend]
  split
  · exact Wall.table_eq s 0 hw hx
  · rename_i hn
    by_contra he
    have hnorm := hK x ⟨Ne.symm he,hx⟩
    exact hn ⟨(Complex.abs_re_le_norm x).trans hnorm,(Complex.abs_im_le_norm x).trans hnorm⟩

end Rounding
