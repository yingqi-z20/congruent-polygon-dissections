module

public import Rounding.PatternNeutralMean
public import Rounding.Physical
public import Rounding.NeutralIntegral

/-! Producing the analytic input to the physical rounding theorem. The values
off the full-measure set D can be filled independently for each edge type.
Only on D are the exact flow identities and equivariance required. -/

@[expose] public section
noncomputable section
namespace Rounding.Pattern
open MeasureTheory
open scoped Classical

variable {Γ : AddSubgroup ℂ} {I S T H : Type} [Fintype I] [Group H] [Fintype H]
    [MulAction H I] [MulAction H S] [MulAction H T]
    {P : Pattern Γ I S T} {D : Set ℂ}

private theorem bound_nat {f : I → ℂ → ℝ} (h : ∀ i, Piecewise D (f i)) :
    ∃ B : ℕ, ∀ i, ∀ x ∈ D, |f i x| ≤ (B : ℝ) := by
  have hfin : (⋃ i, f i '' D).Finite := Set.finite_iUnion (fun i => (h i).finite_image)
  obtain ⟨M,hM⟩ := hfin.isBounded.exists_norm_le
  obtain ⟨B,hB⟩ := exists_nat_gt M
  refine ⟨B,fun i x hx => le_trans ?_ hB.le⟩
  rw [← Real.norm_eq_abs]
  exact hM _ (Set.mem_iUnion.mpr ⟨i,Set.mem_image_of_mem _ hx⟩)

/-- At points outside the source set every outgoing edge has value zero. -/
theorem UnitFlow.source_row {f : I → ℂ → ℝ} (hf : P.UnitFlow D f)
    (s : S) (x : ℂ) (hx : x ∈ D) :
    (∑ i, if P.src i = s then f i x else 0) = if x ∈ P.source s then 1 else 0 := by
  split
  · exact hf.source s x hx ‹_›
  · rename_i hs
    apply Finset.sum_eq_zero
    intro i _
    split
    · rename_i hi
      apply hf.illegal i x hx
      intro he
      exact hs (hi ▸ (P.ends i x he).1)
    · rfl

omit [Fintype H] in
/-- Extend the difference of two equivariant piecewise unit flows. The
source equation gives a zero integral after summing over all edge types.
Transitivity forces the integral of each edge type to vanish separately. -/
theorem Symmetry.neutral_extension (sym : P.Symmetry H D)
    (hD : ∀ᵐ x ∂volume, x ∈ D)
    (hb : ∀ i, Bornology.IsBounded (P.legal i))
    (ht : ∀ i j : I, ∃ h : H, h • i = j) {f u : I → ℂ → ℝ}
    (hf : P.UnitFlow D f) (hu : P.UnitFlow D u)
    (hfp : ∀ i, Piecewise D (f i)) (hup : ∀ i, Piecewise D (u i))
    (he : ∀ i, ∀ x ∈ D, ∀ h : H, f (h • i) (sym.move h (.inl (P.src i)) x) = f i x)
    (heu : ∀ i, ∀ x ∈ D, ∀ h : H, u (h • i) (sym.move h (.inl (P.src i)) x) = u i x) :
    ∃ W : I → ℂ → ℝ, NeutralData W ∧
      (∀ i, ∀ x ∈ D, W i x = f i x - u i x) ∧
      (∀ i, ∀ x ∈ D, ∀ h : H, W (h • i) (sym.move h (.inl (P.src i)) x) = W i x) := by
  have hs (i : I) : Bornology.IsBounded (Function.support (f i - u i) ∩ D) := by
    apply (hb i).subset
    rintro x ⟨hx,hD'⟩
    by_contra h
    exact hx (by rw [Pi.sub_apply,hf.illegal i x hD' h,hu.illegal i x hD' h,sub_zero])
  choose W _hp hW _ha hsup hbound hi hc _hint using
    fun i => ((hfp i).sub (hup i)).analytic_extension (hs i) hD
  have hval (i : I) (x : ℂ) (hx : x ∈ D) : W i x = f i x - u i x := hW i hx
  have heq (i : I) (x : ℂ) (hx : x ∈ D) (h : H) :
      W (h • i) (sym.move h (.inl (P.src i)) x) = W i x := by
    rw [hval _ _ ((sym.move_stable h (.inl (P.src i)) x).mpr hx),hval i x hx,he i x hx h,heu i x hx h]
  refine ⟨W,⟨hbound,hsup,hi,hc,Neutral.integral_zero P.src W hi ?_ ?_⟩,hval,heq⟩
  · intro s
    filter_upwards [hD] with x hx
    rw [← Finset.sum_filter]
    simp_rw [fun i => hval i x hx]
    rw [Finset.sum_sub_distrib,Finset.sum_filter,Finset.sum_filter,
      hf.source_row s x hx,hu.source_row s x hx,sub_self]
  · intro i j
    obtain ⟨h,rfl⟩ := ht i j
    refine ⟨_,Neutral.motion_preserving (sym.move h (.inl (P.src i))),?_⟩
    filter_upwards [hD] with x hx
    exact (heq i x hx h).symm

/-- Uniform constants and an equivariant difference for the rounding
construction. Integrality and translation stability are retained in the
interface for the orbit construction. The analytic step alone uses neither. -/
theorem Symmetry.neutral (sym : P.Symmetry H D)
    (hD : ∀ᵐ x ∂volume, x ∈ D) (_hadd : ∀ x ∈ D, ∀ a : Γ, x + (a : ℂ) ∈ D)
    (hb : ∀ i, Bornology.IsBounded (P.legal i))
    (ht : ∀ i j : I, ∃ h : H, h • i = j) (f w : I → ℂ → ℝ)
    (hf : P.UnitFlow D f) (hw : P.UnitFlow D w)
    (hfp : ∀ i, Piecewise D (f i)) (hwp : ∀ i, Piecewise D (w i))
    (_hint : ∀ i, ∀ x ∈ D, ∃ z : ℤ, f i x = z)
    (he : ∀ i, ∀ x ∈ D, ∀ h : H, f (h • i) (sym.move h (.inl (P.src i)) x) = f i x)
    (hs : ∀ i, ∀ x ∈ D, x ∈ P.legal i → 0 < w i x ∧ w i x < 1) :
    ∃ (w' : I → ℂ → ℝ) (B₀ : ℕ) (ε : ℝ) (W : I → ℂ → ℝ), 0 < ε ∧
      (∀ i, ∀ x ∈ D, |f i x| ≤ (B₀ : ℝ)) ∧ P.UnitFlow D w' ∧
      (∀ i, ∀ x ∈ D, x ∈ P.legal i → ε ≤ w' i x ∧ w' i x ≤ 1-ε) ∧ NeutralData W ∧
      (∀ i, ∀ x ∈ D, W i x = f i x - w' i x) ∧
      (∀ i, ∀ x ∈ D, ∀ h : H, W (h • i) (sym.move h (.inl (P.src i)) x) = W i x) := by
  obtain ⟨B,hB⟩ := bound_nat hfp
  obtain ⟨ε,hε,hslack⟩ := sym.mean_margin hwp hs
  have hm := sym.mean_flow hw
  obtain ⟨W,hW,hval,heq⟩ := sym.neutral_extension hD hb ht hf hm hfp
    (sym.mean_piecewise hwp) he (fun i x _ => sym.mean_invariant w i x)
  exact ⟨sym.mean w,B,ε,W,hε,hB,hm,hslack,hW,hval,heq⟩

end Rounding.Pattern
