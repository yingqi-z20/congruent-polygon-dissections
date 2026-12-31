module

public import Poly.HexStripProjection
public import Poly.HexStripRectangles

@[expose] public section

/-! The projected parallelograms of a given pair of directions tile the
whole closed unit square. We first count points of half-open rectangles
with two step functions, then take closures. -/

noncomputable section
namespace Poly.HexStrip
open Hepta Set

variable {n : ℕ} {ι : Type*}

def cut (u x : ℝ) : ℝ := if u < x then 1 else 0

theorem cut_diff {a b : ℝ} (hab : a < b) (x : ℝ) :
    cut x b - cut x a = if x ∈ Ico a b then 1 else 0 := by
  by_cases h : x < a
  · simp [cut,h,h.trans hab,h.not_ge]
  simp [cut,h,le_of_not_gt h]

theorem cut_prod {a b c d : ℝ} (hab : a < b) (hcd : c < d) (x y : ℝ) :
    (cut x b - cut x a) * (cut y d - cut y c) =
      if (x,y) ∈ Ico a b ×ˢ Ico c d then 1 else 0 := by
  rw [cut_diff hab,cut_diff hcd]
  simp only [mem_prod,ite_and,ite_mul,one_mul,zero_mul]

/-- Corner tests characterize rectangular tilings, with boundary points
included. The test functions can be discontinuous. -/
def RectangleTiling.of_weights [Fintype ι] {S : ℝ} (hS : 0 < S)
    (a b c d : ι → ℝ) (hab : ∀ i, a i < b i) (hcd : ∀ i, c i < d i)
    (hw : ∀ F G : ℝ → ℝ, ∑ i, (F (b i) - F (a i)) * (G (d i) - G (c i)) =
       (F S - F 0) * (G S - G 0)) : RectangleTiling ι S := by
  classical
  let R (i) := Ico (a i) (b i) ×ˢ Ico (c i) (d i)
  let Q := Ico 0 S ×ˢ Ico 0 S
  let L (p : ℝ × ℝ) : Finset ι := Finset.univ.filter (fun i => p ∈ R i)
  have count (p : ℝ × ℝ) : (L p).card = if p ∈ Q then 1 else 0 := by
    obtain ⟨x,y⟩ := p
    have h := hw (cut x) (cut y)
    simp only [cut_prod (hab _) (hcd _),cut_prod hS hS,Finset.sum_boole] at h
    exact_mod_cast h
  have mem (p : ℝ × ℝ) (i : ι) : i ∈ L p ↔ p ∈ R i := by simp [L]
  have cover : (⋃ i, R i) = Q := by
    ext p
    rw [mem_iUnion]
    have e : (∃ i, p ∈ R i) ↔ 0 < (L p).card := by
      simp only [Finset.card_pos,Finset.Nonempty,mem]
    rw [e,count]
    split <;> simp_all only [zero_lt_one,lt_self_iff_false]
  refine ⟨a,b,c,d,hab,hcd,?_,?_⟩
  · have e := congrArg closure cover
    rw [closure_iUnion_of_finite] at e
    simpa only [R,Q,closure_prod_eq,closure_Ico (hab _).ne,closure_Ico (hcd _).ne,
      closure_Ico hS.ne] using e
  · intro i j hne
    simp only [interior_prod_eq,interior_Icc]
    refine disjoint_left.mpr (fun p hi hj => ?_)
    have hi' := (mem p i).mpr ⟨Ioo_subset_Ico_self hi.1,Ioo_subset_Ico_self hi.2⟩
    have hj' := (mem p j).mpr ⟨Ioo_subset_Ico_self hj.1,Ioo_subset_Ico_self hj.2⟩
    have hp : p ∈ Q := cover ▸ mem_iUnion.mpr ⟨i,(mem p i).mp hi'⟩
    obtain ⟨k,hk⟩ := Finset.card_eq_one.mp ((count p).trans (ite_eq_left hp))
    rw [hk,Finset.mem_singleton] at hi' hj'
    exact hne (hi'.trans hj'.symm)

namespace Paving.Axes
variable {T : Paving (2*n) ι} (A : T.Axes)

/-- The indices of the nondegenerate rectangles in the projection. -/
abbrev Pair (i j : Fin n) :=
  {t : ι // (i = A.U t ∧ j = A.V t) ∨ (i = A.V t ∧ j = A.U t)}

def amount (i : Fin n) (t : ι) : ℝ := if i = A.U t then A.a t else A.b t

theorem amount_ne (i : Fin n) (t : ι) : A.amount i t ≠ 0 := by
  unfold amount; split
  · exact A.ha t
  · exact A.hb t

variable [Fintype ι]

def lo (hn : 3 ≤ n) (i : Fin n) (t : ι) : ℝ :=
  min ((T.coord hn i).F (T.p t)) ((T.coord hn i).F (T.p t) + A.amount i t)

def hi (hn : 3 ≤ n) (i : Fin n) (t : ι) : ℝ :=
  max ((T.coord hn i).F (T.p t)) ((T.coord hn i).F (T.p t) + A.amount i t)

theorem size (hn : 3 ≤ n) (i : Fin n) (t : ι) :
    A.hi hn i t - A.lo hn i t = |A.amount i t| := by
  have h := inc_endpoints id ((T.coord hn i).F (T.p t)) (A.amount i t)
  rw [inc_id] at h
  exact h.symm

theorem strict (hn : 3 ≤ n) (i : Fin n) (t : ι) :
    A.lo hn i t < A.hi hn i t := by
  rw [← sub_pos,A.size]
  exact abs_pos.mpr (A.amount_ne i t)

theorem rect_pair (hn : 3 ≤ n) (i j : Fin n) (F G : ℝ → ℝ) (t : A.Pair i j) :
    A.rect hn i j F G t.val = (F (A.hi hn i t.val) - F (A.lo hn i t.val)) *
      (G (A.hi hn j t.val) - G (A.lo hn j t.val)) := by
  obtain ⟨t,h⟩ := t
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
    simp [rect,inc_endpoints,hi,lo,amount,A.distinct t,(A.distinct t).symm]

theorem sum_pair (hn : 3 ≤ n) {i j : Fin n} (hij : i ≠ j) (F G : ℝ → ℝ) :
    (∑ t : A.Pair i j, (F (A.hi hn i t.val) - F (A.lo hn i t.val)) *
      (G (A.hi hn j t.val) - G (A.lo hn j t.val))) = (F 1 - F 0) * (G 1 - G 0) := by
  let p (t : ι) := (i = A.U t ∧ j = A.V t) ∨ (i = A.V t ∧ j = A.U t)
  have hp : ∀ t, t ∈ Finset.univ.filter p ↔ p t := by simp
  simp_rw [← A.rect_pair hn i j F G]
  rw [← Finset.sum_subtype _ hp,Finset.sum_filter]
  have h (t : ι) : (if p t then A.rect hn i j F G t else 0) = A.rect hn i j F G t := by
    split
    · rfl
    · rename_i h
      rw [rect,ite_eq_right (not_or.mp h).1,ite_eq_right (not_or.mp h).2,zero_add]
  exact (Finset.sum_congr rfl (fun t _ => h t)).trans ((A.sum_rect hn i j F G).trans (ite_eq_right hij))

/-- Exact tiling by the projected rectangles. -/
def square (hn : 3 ≤ n) {i j : Fin n} (hij : i ≠ j) : RectangleTiling (A.Pair i j) 1 :=
  RectangleTiling.of_weights one_pos
    (fun t => A.lo hn i t.val) (fun t => A.hi hn i t.val)
    (fun t => A.lo hn j t.val) (fun t => A.hi hn j t.val)
    (fun t => A.strict hn i t.val) (fun t => A.strict hn j t.val) (A.sum_pair hn hij)

/-- All first generating vectors have the same length w in side units. -/
theorem integral (hn : 3 ≤ n) {w : ℝ} (hw : 0 < w) (ha : ∀ t, |A.a t| = w) :
    ∃ q : ℕ, 0 < q ∧ 1 = q*w := by
  let i : Fin n := ⟨0,by omega⟩
  let j : Fin n := ⟨1,by omega⟩
  have hij : i ≠ j := by simp [i,j]
  apply (A.square hn hij).side_integral one_pos hw
  rintro ⟨t,ht⟩
  change A.hi hn i t - A.lo hn i t = w ∨ A.hi hn j t - A.lo hn j t = w
  rw [A.size,A.size]
  rcases ht with h|h
  · exact Or.inl (by rw [amount,ite_eq_left h.1,ha])
  · exact Or.inr (by rw [amount,ite_eq_left h.2,ha])

end Paving.Axes
end Poly.HexStrip
