module

public import Rounding.NeutralPlane

@[expose] public section

/-! Average the strict weights before comparing integrals. The row theorem
works at either endpoint of an edge, with the starting point recovered
by an equivariant function of its label and the point being tested. -/

noncomputable section
namespace Rounding.Neutral
open MeasureTheory
open scoped Classical

variable (G : Type) [Group G] [Fintype G] {I S : Type} [Fintype I]
    [MulAction G I] [MulAction G S] [MulAction G ℂ]

/-- For source rows take p i x = x. For target rows with displacement v i
take p i x = x - v i. Only the pullback of w by the action is averaged. -/
theorem symmetrize_rows (layer : I → S) (p : I → ℂ → ℂ) (f w : I → ℂ → ℝ)
    (hμ : ∀ g : G, MeasurePreserving (fun x : ℂ => g • x) volume volume)
    (hl : ∀ (g : G) (i : I), layer (g • i) = g • layer i)
    (hp : ∀ (g : G) (i : I) (x : ℂ), p (g • i) (g • x) = g • p i x)
    (hf : ∀ (g : G) (i : I), ∀ᵐ x ∂volume, f (g • i) (g • p i x) = f i (p i x))
    (hrow : ∀ a, ∀ᵐ x ∂volume, (∑ i, if layer i = a then f i (p i x) else 0) =
      ∑ i, if layer i = a then w i (p i x) else 0) :
    ∀ a, ∀ᵐ x ∂volume, (∑ i, if layer i = a then f i (p i x) else 0) =
      ∑ i, if layer i = a then symmetrize G w i (p i x) else 0 := by
  intro a
  let s := Finset.univ.filter (fun i => layer i = a)
  have good (g : G) : ∀ᵐ x ∂volume,
      (∑ i ∈ s, w (g • i) (g • p i x)) = ∑ i ∈ s, f i (p i x) := by
    filter_upwards [(hμ g).quasiMeasurePreserving.ae (hrow (g • a)),
      ae_all_iff.mpr (hf g)] with x hx hi
    have reindex (u : I → ℂ → ℝ) :
        (∑ i ∈ s, u (g • i) (g • p i x)) =
          ∑ i, if layer i = g • a then u i (p i (g • x)) else 0 := by
      unfold s
      rw [Finset.sum_filter]
      apply Fintype.sum_equiv (MulAction.toPerm g)
      intro i
      simp only [MulAction.toPerm_apply,hl,smul_left_cancel_iff,hp]
    exact (reindex w).trans (hx.symm.trans ((reindex f).symm.trans
      (Finset.sum_congr rfl (fun i _ => hi i))))
  filter_upwards [ae_all_iff.mpr good] with x hx
  rw [← Finset.sum_filter,← Finset.sum_filter]
  exact (average_row_map G (fun b : I × ℂ => w b.1 b.2) s
    (fun i => (i,p i x)) hx).symm

/-- After averaging the real weights, equivariance of f and transitivity
on the edge labels force every edge-label difference to have zero mean. -/
theorem integral_symmetrize_zero (src : I → S) (f w : I → ℂ → ℝ)
    (hμ : ∀ g : G, MeasurePreserving (fun x : ℂ => g • x) volume volume)
    (hl : ∀ (g : G) (i : I), src (g • i) = g • src i)
    (ht : ∀ i j : I, ∃ g : G, g • i = j)
    (hf : ∀ i, Integrable (f i) volume) (hw : ∀ i, Integrable (w i) volume)
    (hi : ∀ (g : G) (i : I), ∀ᵐ x ∂volume, f (g • i) (g • x) = f i x)
    (hrow : ∀ a, ∀ᵐ x ∂volume,
      (∑ i, if src i = a then f i x else 0) = ∑ i, if src i = a then w i x else 0) :
    ∀ i, (∫ x, f i x - symmetrize G w i x ∂volume) = 0 := by
  have hr := symmetrize_rows G src (fun _ x => x) f w hμ hl (fun _ _ _ => rfl) hi hrow
  refine integral_sub_zero src f (symmetrize G w) hf
    (symmetrize_integrable G w hμ hw) hr ?_
  intro i j
  obtain ⟨g,rfl⟩ := ht i j
  refine ⟨_,hμ g,?_⟩
  filter_upwards [hi g i] with x hx
  exact ⟨hx.symm,(symmetrize_invariant G w g i x).symm⟩

end Rounding.Neutral
