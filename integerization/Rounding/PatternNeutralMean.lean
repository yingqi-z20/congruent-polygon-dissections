module

public import Rounding.PatternStar
public import Rounding.LayerAction
public import Mathlib.Analysis.Normed.Affine.MazurUlam
public import Rounding.NeutralAverage
public import Rounding.Wall

/-! Symmetrizing a flow by the diagonal action on edge types and source points.
The source and target may have different coordinate shifts. The target
identity uses the compatibility of these shifts with the edge displacement. -/

@[expose] public section
noncomputable section
namespace Rounding.Pattern
open MeasureTheory
open scoped Classical

variable {Γ : AddSubgroup ℂ} {I S T H : Type} [Group H] [Fintype H]
    [MulAction H I] [MulAction H S] [MulAction H T]
    {P : Pattern Γ I S T} {D : Set ℂ}

namespace Symmetry
variable (sym : P.Symmetry H D)

@[instance_reducible] private def diagonal : MulAction H (I × ℂ) where
  smul h a := (h • a.1, sym.move h (.inl (P.src a.1)) a.2)
  one_smul a := by
    change ((1 : H) • a.1, sym.move 1 (.inl (P.src a.1)) a.2) = a
    rw [one_smul,sym.move_one]
  mul_smul h k a := by
    change ((h*k) • a.1, sym.move (h*k) (.inl (P.src a.1)) a.2) =
      (h • k • a.1, sym.move h (.inl (P.src (k • a.1))) (sym.move k (.inl (P.src a.1)) a.2))
    rw [mul_smul,sym.move_mul,sym.src,actTag_inl]

def mean (w : I → ℂ → ℝ) (i : I) (x : ℂ) : ℝ :=
  (∑ h : H, w (h • i) (sym.move h (.inl (P.src i)) x)) / (Fintype.card H : ℝ)

theorem mean_invariant (w : I → ℂ → ℝ) (i : I) (x : ℂ) (h : H) :
    sym.mean w (h • i) (sym.move h (.inl (P.src i)) x) = sym.mean w i x := by
  let _ := sym.diagonal
  exact Neutral.average_invariant H (Function.uncurry w) h (i,x)

theorem mean_flow [Fintype I] {w : I → ℂ → ℝ} (hw : P.UnitFlow D w) : P.UnitFlow D (sym.mean w) := by
  let _ := sym.diagonal
  constructor
  · intro i x hx hi
    apply Neutral.average_zero H (Function.uncurry w) (i,x)
    exact fun h => hw.illegal _ _ ((sym.move_stable h (.inl (P.src i)) x).mpr hx)
      (mt (sym.legal h i x hx).mp hi)
  · intro s x hx hs
    rw [← Finset.sum_filter]
    apply Neutral.average_row_map H (Function.uncurry w) _ (fun i => (i,x))
    intro h
    rw [Finset.sum_filter]
    apply Eq.trans _ (hw.source (h • s) _ ((sym.move_stable h (.inl s) x).mpr hx)
      ((sym.source h s x hx).mpr hs))
    apply Fintype.sum_equiv (MulAction.toPerm h)
    intro i
    simp only [MulAction.toPerm_apply,sym.src,smul_left_cancel_iff]
    split
    · rename_i hi
      subst s
      rfl
    · rfl
  · intro t y hy ht
    rw [← Finset.sum_filter]
    apply Neutral.average_row_map H (Function.uncurry w) _ (fun i => (i,y - (P.v i : ℂ)))
    intro h
    rw [Finset.sum_filter]
    apply Eq.trans _ (hw.target (h • t) _ ((sym.move_stable h (.inr t) y).mpr hy)
      ((sym.target h t y hy).mpr ht))
    apply Fintype.sum_equiv (MulAction.toPerm h)
    intro i
    simp only [MulAction.toPerm_apply,sym.dst,smul_left_cancel_iff]
    split
    · rename_i hi
      subst t
      exact congrArg (w (h • i)) (sym.move_back h i y)
    · rfl

theorem mean_piecewise {w : I → ℂ → ℝ} (hw : ∀ i, Piecewise D (w i)) (i : I) :
    Piecewise D (sym.mean w i) := by
  have hh (h : H) : Piecewise D (fun x => w (h • i) (sym.move h (.inl (P.src i)) x)) :=
    (hw (h • i)).comp_affine
      (sym.move h (.inl (P.src i))).toRealAffineIsometryEquiv.toAffineEquiv.toAffineMap
      (fun x hx => (sym.move_stable h (.inl (P.src i)) x).mpr hx)
  unfold Piecewise at hh
  choose s hs using hh
  refine ⟨Finset.univ.biUnion s,?_⟩
  intro x hx y hy e
  unfold mean
  congr 1
  exact Finset.sum_congr rfl fun h hmem => hs h x hx y hy fun l hl =>
    e l (Finset.mem_biUnion.mpr ⟨h,hmem,hl⟩)

theorem mean_margin [Finite I] {w : I → ℂ → ℝ} (hw : ∀ i, Piecewise D (w i))
    (hs : ∀ i, ∀ x ∈ D, x ∈ P.legal i → 0 < w i x ∧ w i x < 1) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ i, ∀ x ∈ D, x ∈ P.legal i →
      ε ≤ sym.mean w i x ∧ sym.mean w i x ≤ 1-ε := by
  let _ := sym.diagonal
  obtain ⟨ε,hε,h⟩ := Piecewise.uniform_margin (D := fun i => D ∩ P.legal i) (w := w)
    (fun i => (hw i).mono Set.inter_subset_left) (fun i x hx => hs i x hx.1 hx.2)
  refine ⟨ε,hε,?_⟩
  intro i x hx hi
  apply Neutral.average_bounds H (Function.uncurry w) (i,x)
  exact fun k => h (k • i) _
    ⟨(sym.move_stable k (.inl (P.src i)) x).mpr hx,(sym.legal k i x hx).mpr hi⟩

end Symmetry
end Rounding.Pattern
