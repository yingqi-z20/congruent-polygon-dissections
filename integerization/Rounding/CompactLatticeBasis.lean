module

public import Rounding.Saturation
public import Mathlib.Analysis.Normed.Group.Quotient

/-! Period lattices of rank two in the plane. A basis of the full lattice
gives an exact half-open fundamental parallelogram, even when the two
distinguished periods generate only a finite-index subgroup. -/

@[expose] public section
noncomputable section
namespace Rounding
open MeasureTheory Module

structure LatticeFacts (L : AddSubgroup ℂ) : Prop where
  discrete : DiscreteTopology L
  closed : IsClosed (L : Set ℂ)
  countable : Countable L
  finite : ∀ s : Set ℂ, Bornology.IsBounded s → (s ∩ (L : Set ℂ)).Finite
  compact : CompactSpace (ℂ ⧸ L)
  metrizable : TopologicalSpace.MetrizableSpace (ℂ ⧸ L)
  domain : ∃ F : Set ℂ, MeasurableSet F ∧ Bornology.IsBounded F ∧
    IsAddFundamentalDomain L F volume ∧ ∀ x : ℂ, ∃! v : L, (v : ℂ) + x ∈ F

theorem lattice_discrete (L : AddSubgroup ℂ)
    (hf : ∀ s : Set ℂ, Bornology.IsBounded s → (s ∩ (L : Set ℂ)).Finite) :
    DiscreteTopology L := by
  apply discreteTopology_iff_isOpen_singleton_zero.mpr
  apply isOpen_singleton_of_finite_mem_nhds (0 : L)
    (Metric.closedBall_mem_nhds _ (by norm_num : (0 : ℝ) < 1))
  apply Set.Finite.of_finite_image (f := L.subtype) ?_ L.subtype_injective.injOn
  apply (hf (Metric.closedBall 0 1) Metric.isBounded_closedBall).subset
  rintro _ ⟨x,hx,rfl⟩
  exact ⟨hx,x.prop⟩

theorem lattice_basis (L : AddSubgroup ℂ) [DiscreteTopology L]
    {a b : ℂ} (ha : a ∈ L) (hb : b ∈ L) (hab : LinearIndependent ℝ ![a,b]) :
    ∃ e : Basis (Fin 2) ℝ ℂ, (Submodule.span ℤ (Set.range e)).toAddSubgroup = L := by
  let S := L.toIntSubmodule
  let _ : DiscreteTopology S := inferInstanceAs (DiscreteTopology L)
  have hsp : Set.range ![a,b] ⊆ (S : Set ℂ) := by
    rw [Matrix.range_cons_cons_empty]
    exact Set.insert_subset ha (Set.singleton_subset_iff.mpr hb)
  have htop : Submodule.span ℝ (Set.range ![a,b]) = ⊤ :=
    hab.span_eq_top_of_card_eq_finrank (by rw [Fintype.card_fin,Complex.finrank_real_complex])
  have hS : IsZLattice ℝ S :=
    ⟨top_unique (htop ▸ Submodule.span_mono (R := ℝ) hsp)⟩
  let e := finBasisOfFinrankEq ℤ S ((ZLattice.rank ℝ S).trans Complex.finrank_real_complex)
  exact ⟨e.ofZLatticeBasis ℝ S,by
    rw [e.ofZLatticeBasis_span ℝ S]
    exact L.toIntSubmodule_toAddSubgroup⟩

theorem compact_quotient_of_bounded_representatives (L : AddSubgroup ℂ)
    {F : Set ℂ} (hf : Bornology.IsBounded F)
    (hcover : ∀ x : ℂ, ∃ v : L, (v : ℂ) + x ∈ F) :
    CompactSpace (ℂ ⧸ L) := by
  let q := QuotientAddGroup.mk' L
  have hq : q '' closure F = Set.univ := by
    apply Set.eq_univ_of_forall
    intro z
    obtain ⟨x,rfl⟩ := QuotientAddGroup.mk_surjective z
    obtain ⟨v,hv⟩ := hcover x
    refine ⟨v+x,subset_closure hv,?_⟩
    have h0 : q v = 0 := (QuotientAddGroup.eq_zero_iff _).mpr v.prop
    rw [map_add,h0,zero_add]
    rfl
  have hi := hf.isCompact_closure.image (show Continuous q from QuotientAddGroup.continuous_mk)
  rw [hq] at hi
  exact ⟨hi⟩

theorem lattice_facts (L : AddSubgroup ℂ)
    (hf : ∀ s : Set ℂ, Bornology.IsBounded s → (s ∩ (L : Set ℂ)).Finite)
    {a b : ℂ} (ha : a ∈ L) (hb : b ∈ L) (hab : LinearIndependent ℝ ![a,b]) :
    LatticeFacts L := by
  have hd := lattice_discrete L hf
  obtain ⟨e,he⟩ := lattice_basis L ha hb hab
  have hc : Countable L := by
    rw [← he]
    exact inferInstanceAs (Countable (Submodule.span ℤ (Set.range e)))
  have hdom : IsAddFundamentalDomain L (ZSpan.fundamentalDomain e) volume := by
    rw [← he]
    exact ZSpan.isAddFundamentalDomain' e volume
  have hu : ∀ x : ℂ, ∃! v : L, (v : ℂ) + x ∈ ZSpan.fundamentalDomain e := by
    rw [← he]
    exact ZSpan.exist_unique_vadd_mem_fundamentalDomain e
  have hbd := ZSpan.fundamentalDomain_isBounded e
  exact ⟨hd,AddSubgroup.isClosed_of_discreteTopology,hc,hf,
    compact_quotient_of_bounded_representatives L hbd (fun x => (hu x).exists),inferInstance,
    ZSpan.fundamentalDomain e,ZSpan.fundamentalDomain_measurableSet e,hbd,hdom,hu⟩

end Rounding
