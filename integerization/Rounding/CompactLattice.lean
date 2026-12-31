module

public import Rounding.CompactLatticeBasis

/-! The compact quotient associated to a lattice projection and the
homomorphism from the grid giving its dense translation action. -/

@[expose] public section
noncomputable section
namespace Rounding
variable {d : ℕ} {Γ : AddSubgroup ℂ}

/-- Physical periods are the image of the entire kernel, including all
cosets of the original periods that represent torsion. -/
def periods (P : Γ →+ Grid d) : AddSubgroup ℂ := P.ker.map Γ.subtype

@[simp] theorem mem_periods (P : Γ →+ Grid d) (x : Γ) :
    (x : ℂ) ∈ periods P ↔ P x = 0 := by
  constructor
  · intro h
    obtain ⟨y,hy,he⟩ := AddSubgroup.mem_map.mp h
    exact Γ.subtype_injective he ▸ (show P y = 0 from hy)
  · intro hx
    exact AddSubgroup.mem_map.mpr ⟨x,hx,rfl⟩

theorem periods_finite (P : Γ →+ Grid d)
    (hf : ∀ R : ℝ, {x : Γ | P x = 0 ∧ ‖(x : ℂ)‖ ≤ R}.Finite)
    (s : Set ℂ) (hs : Bornology.IsBounded s) : (s ∩ (periods P : Set ℂ)).Finite := by
  obtain ⟨R,hR⟩ := hs.subset_closedBall 0
  apply ((hf R).image Γ.subtype).subset
  rintro z ⟨hz,h⟩
  obtain ⟨x,hx,rfl⟩ := AddSubgroup.mem_map.mp h
  refine ⟨x,⟨hx,?_⟩,rfl⟩
  have hnorm := Metric.mem_closedBall.mp (hR hz)
  rw [dist_zero_right] at hnorm
  exact hnorm

theorem periods_facts (P : Γ →+ Grid d)
    (hf : ∀ R : ℝ, {x : Γ | P x = 0 ∧ ‖(x : ℂ)‖ ≤ R}.Finite)
    {a b : Γ} (ha : P a = 0) (hb : P b = 0)
    (hab : LinearIndependent ℝ ![(a : ℂ), (b : ℂ)]) :
    LatticeFacts (periods P) :=
  lattice_facts (periods P) (periods_finite P hf)
    ((mem_periods P a).mpr ha) ((mem_periods P b).mpr hb) hab

theorem dense_rotation (P : Γ →+ Grid d) (hP : Function.Surjective P)
    (hΓ : Dense (Γ : Set ℂ)) :
    ∃ τ : Grid d →+ (ℂ ⧸ periods P),
      (∀ x : Γ, τ (P x) = QuotientAddGroup.mk (x : ℂ)) ∧ DenseRange τ ∧
      Function.Injective τ := by
  obtain ⟨β,hβ⟩ := grid_section P hP
  let q := QuotientAddGroup.mk' (periods P)
  let τ := q.comp (Γ.subtype.comp β)
  have he (x : Γ) : τ (P x) = QuotientAddGroup.mk (x : ℂ) := by
    change QuotientAddGroup.mk (β (P x) : ℂ) = QuotientAddGroup.mk (x : ℂ)
    rw [QuotientAddGroup.eq]
    change ((-β (P x) + x : Γ) : ℂ) ∈ periods P
    rw [mem_periods,map_add,map_neg,hβ,neg_add_cancel]
  refine ⟨τ,he,?_,?_⟩
  · have hq : DenseRange q := QuotientAddGroup.mk_surjective.denseRange
    have e : τ ∘ P = q ∘ Γ.subtype := funext he
    apply DenseRange.of_comp (g := P)
    rw [e]
    exact hq.comp hΓ.denseRange_subtypeVal QuotientAddGroup.continuous_mk
  · intro x y h
    have hm : ((-β x + β y : Γ) : ℂ) ∈ periods P := QuotientAddGroup.eq.mp h
    rw [mem_periods,map_add,map_neg,hβ,hβ] at hm
    exact neg_add_eq_zero.mp hm

end Rounding
