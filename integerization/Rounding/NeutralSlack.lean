module

public import Rounding.NeutralIntegral

@[expose] public section

/-! Strict weights with finitely many legal values have a common margin.
Including 1/2 as a candidate also handles the empty set of legal edges. -/

noncomputable section
namespace Rounding.Neutral
open MeasureTheory
open scoped Classical

theorem values_slack {W : Set ℝ} (hf : W.Finite) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1/2 ∧
      ∀ u ∈ W, 0 < u → u < 1 → ε ≤ u ∧ u ≤ 1-ε := by
  let s := (hf.toFinset.filter (fun u => 0 < u ∧ u < 1)).image (fun u => min u (1-u))
  let t := insert (1/2:ℝ) s
  obtain ⟨ε,hε,hmin⟩ := t.exists_min_image id (Finset.insert_nonempty _ _)
  refine ⟨ε,?_,hmin _ (Finset.mem_insert_self _ _),?_⟩
  · rcases Finset.mem_insert.mp hε with h|h
    · rw [h]
      norm_num
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp h
    obtain ⟨h₁,h₂⟩ := (Finset.mem_filter.mp hu).2
    exact lt_min h₁ (sub_pos.mpr h₂)
  · intro u hu hlo hhi
    have h : ε ≤ min u (1-u) := hmin _ (Finset.mem_insert_of_mem
      (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hf.mem_toFinset.mpr hu,hlo,hhi⟩)))
    exact ⟨h.trans (min_le_left _ _),by linarith [h.trans (min_le_right _ _)]⟩

theorem finite_slack {A : Type} (w : A → ℝ) (legal : Set A)
    (hf : (w '' legal).Finite) (hs : ∀ x ∈ legal, 0 < w x ∧ w x < 1) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1/2 ∧ ∀ x ∈ legal, ε ≤ w x ∧ w x ≤ 1-ε := by
  obtain ⟨ε,hε,hhalf,h⟩ := values_slack hf
  exact ⟨ε,hε,hhalf,fun x hx => h _ (Set.mem_image_of_mem w hx) (hs x hx).1 (hs x hx).2⟩

variable {I : Type} [Fintype I]

/-- Values taken on the exceptional null sets may even be unrestricted. -/
theorem essential_slack (w : I → ℂ → ℝ) (legal : I → Set ℂ)
    (W : I → Set ℝ) (hf : ∀ i, (W i).Finite)
    (hs : ∀ i, ∀ᵐ x ∂volume, x ∈ legal i → w i x ∈ W i ∧ 0 < w i x ∧ w i x < 1) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1/2 ∧ ∀ i, ∀ᵐ x ∂volume,
      x ∈ legal i → ε ≤ w i x ∧ w i x ≤ 1-ε := by
  obtain ⟨ε,hε,hhalf,h⟩ := values_slack (Set.finite_iUnion hf)
  refine ⟨ε,hε,hhalf,fun i => ?_⟩
  filter_upwards [hs i] with x hx
  intro hl
  obtain ⟨hm,ha,hb⟩ := hx hl
  exact h _ (Set.mem_iUnion.mpr ⟨i,hm⟩) ha hb

theorem finite_slack_ae (w : I → ℂ → ℝ) (legal : I → Set ℂ)
    (hf : ∀ i, (w i '' legal i).Finite)
    (hs : ∀ i, ∀ᵐ x ∂volume, x ∈ legal i → 0 < w i x ∧ w i x < 1) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1/2 ∧ ∀ i, ∀ᵐ x ∂volume,
      x ∈ legal i → ε ≤ w i x ∧ w i x ≤ 1-ε := by
  apply essential_slack w legal (fun i => w i '' legal i) hf
  intro i
  filter_upwards [hs i] with x hx
  exact fun hl => ⟨Set.mem_image_of_mem _ hl,hx hl⟩

end Rounding.Neutral
