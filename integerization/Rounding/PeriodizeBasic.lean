module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Haar.Quotient

/-! Periodize a boundedly supported function on the plane. On any bounded
set of representatives, only finitely many lattice shifts contribute. -/

@[expose] public section
noncomputable section
namespace Rounding
open MeasureTheory Set
open scoped ENNReal
variable {L : AddSubgroup ℂ} {F : Set ℂ} {D : ℂ → ℝ}
open Filter Topology
open scoped Pointwise

def periodize (L : AddSubgroup ℂ) (D : ℂ → ℝ) : (ℂ ⧸ L) → ℝ :=
  QuotientAddGroup.automorphize D

theorem periodize_mk (L : AddSubgroup ℂ) (D : ℂ → ℝ) (x : ℂ) :
    periodize L D (QuotientAddGroup.mk x) = ∑' l : L, D (x + (l : ℂ)) := by
  change (∑' l : L.op, D (l +ᵥ x)) = _
  exact (L.equivOp.tsum_eq (fun l => D (l +ᵥ x))).symm

theorem fundamental_op (hfd : IsAddFundamentalDomain L F volume) :
    IsAddFundamentalDomain L.op F volume := by
  refine hfd.preimage_of_equiv (MeasurePreserving.id volume).quasiMeasurePreserving
    L.equivOp.bijective ?_
  intro l x
  exact add_comm x (l : ℂ)

theorem periodize_finite
    (hL : ∀ s : Set ℂ, Bornology.IsBounded s → (s ∩ (L : Set ℂ)).Finite)
    (hs : Bornology.IsBounded (Function.support D)) (S : Set ℂ)
    (hS : Bornology.IsBounded S) :
    ∃ t : Finset L, ∀ x ∈ S,
      periodize L D (QuotientAddGroup.mk x) = ∑ l ∈ t, D (x + (l : ℂ)) := by
  have hfin := (hL _ (hs.sub hS)).preimage (f := (Subtype.val : L → ℂ))
    (Subtype.val_injective.injOn)
  refine ⟨hfin.toFinset,?_⟩
  intro x hx
  rw [periodize_mk]
  apply tsum_eq_sum
  intro l hl
  by_contra h
  apply hl
  rw [hfin.mem_toFinset]
  exact ⟨⟨x+(l:ℂ),h,x,hx,add_sub_cancel_left x (l : ℂ)⟩,l.property⟩

private theorem bounded_representatives (L : AddSubgroup ℂ) [CompactSpace (ℂ ⧸ L)] :
    ∃ S : Set ℂ, Bornology.IsBounded S ∧ ∀ z : ℂ ⧸ L, ∃ x ∈ S, QuotientAddGroup.mk x = z := by
  let π : ℂ → ℂ ⧸ L := QuotientAddGroup.mk
  let U (r : ℝ) := π '' Metric.ball 0 r
  have hopen (r) : IsOpen (U r) := QuotientAddGroup.isOpenMap_coe _ Metric.isOpen_ball
  have hcov : Set.univ ⊆ ⋃ r, U r := by
    intro z _
    obtain ⟨x,rfl⟩ := QuotientAddGroup.mk_surjective z
    exact mem_iUnion.mpr ⟨dist x 0 + 1, x, Metric.mem_ball.mpr (by linarith), rfl⟩
  obtain ⟨t,ht⟩ := isCompact_univ.elim_finite_subcover U hopen hcov
  obtain ⟨R,hR⟩ := t.finite_toSet.bddAbove
  refine ⟨Metric.ball 0 R,Metric.isBounded_ball,?_⟩
  intro z
  obtain ⟨r,hr,x,hx,rfl⟩ := mem_iUnion₂.mp (ht (mem_univ z))
  exact ⟨x, Metric.ball_subset_ball (hR hr) hx, rfl⟩

theorem periodize_bounded [CompactSpace (ℂ ⧸ L)]
    (hL : ∀ s : Set ℂ, Bornology.IsBounded s → (s ∩ (L : Set ℂ)).Finite)
    (hb : ∃ K : ℝ, ∀ x, |D x| ≤ K) (hs : Bornology.IsBounded (Function.support D)) :
    ∃ K : ℝ, ∀ x, |periodize L D x| ≤ K := by
  obtain ⟨K,hK⟩ := hb
  obtain ⟨S,hS,hrep⟩ := bounded_representatives L
  obtain ⟨t,ht⟩ := periodize_finite hL hs S hS
  refine ⟨t.card • K, ?_⟩
  intro z
  obtain ⟨x,hx,rfl⟩ := hrep z
  rw [ht x hx]
  exact (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_card_nsmul _ _ _
    (fun _ _ => hK _))

end Rounding
