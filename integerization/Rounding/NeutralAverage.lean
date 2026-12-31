module

public import Rounding.NeutralSlack

@[expose] public section

/-! Finite-group averaging of edge weights. A row can be either a
source star or a target star, indexed by arbitrary labels. -/

noncomputable section
namespace Rounding.Neutral
open scoped Classical

variable (G : Type) [Group G] [Fintype G] {A : Type} [MulAction G A]

def average (w : A → ℝ) (a : A) := (∑ g : G, w (g • a)) / (Fintype.card G : ℝ)

theorem average_invariant (w : A → ℝ) (g : G) (a : A) :
    average G w (g • a) = average G w a := by
  simp only [average,← mul_smul]
  exact congrArg (fun x => x / (Fintype.card G : ℝ))
    (Equiv.sum_comp (Equiv.mulRight g) (fun h => w (h • a)))

theorem average_row_map {J : Type} (w : A → ℝ) (s : Finset J) (a : J → A) {u : ℝ}
    (h : ∀ g : G, (∑ j ∈ s, w (g • a j)) = u) :
    (∑ j ∈ s, average G w (a j)) = u := by
  unfold average
  rw [← Finset.sum_div,Finset.sum_comm,Finset.sum_congr rfl (fun g _ => h g),
    Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  exact mul_div_cancel_left₀ _ (by exact_mod_cast Fintype.card_ne_zero)

theorem average_row (w : A → ℝ) (s : Finset A) {u : ℝ}
    (h : ∀ g : G, (∑ a ∈ s, w (g • a)) = u) :
    (∑ a ∈ s, average G w a) = u :=
  average_row_map G w s id h

theorem average_zero (w : A → ℝ) (a : A) (h : ∀ g : G, w (g • a) = 0) :
    average G w a = 0 := by
  simp [average,h]

theorem average_bounds (w : A → ℝ) (a : A) {l u : ℝ}
    (h : ∀ g : G, l ≤ w (g • a) ∧ w (g • a) ≤ u) :
    l ≤ average G w a ∧ average G w a ≤ u := by
  have hp : 0 < (Fintype.card G : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [average,le_div_iff₀ hp,div_le_iff₀ hp]
  constructor
  · rw [mul_comm l,← nsmul_eq_mul,← Finset.card_univ,← Finset.sum_const]
    exact Finset.sum_le_sum fun g _ => (h g).1
  · rw [mul_comm u,← nsmul_eq_mul,← Finset.card_univ,← Finset.sum_const]
    exact Finset.sum_le_sum fun g _ => (h g).2

theorem average_finite (w : A → ℝ) (legal : Set A)
    (hl : ∀ (g : G) (a : A), a ∈ legal → g • a ∈ legal)
    (hf : (w '' legal).Finite) :
    ((average G w) '' legal).Finite := by
  let _ := hf.fintype
  let agg (v : G → (w '' legal)) := (∑ g, (v g).val) / (Fintype.card G : ℝ)
  apply (Set.finite_range agg).subset
  rintro _ ⟨a,ha,rfl⟩
  exact ⟨fun g => ⟨w (g • a),Set.mem_image_of_mem w (hl g a ha)⟩,rfl⟩

/-- The orbit average of a feasible weight is equivariant, vanishes off
the legal set, has finite range there and retains the original margin. -/
theorem average_feasible (w : A → ℝ) (legal : Set A)
    (hl : ∀ (g : G) (a : A), g • a ∈ legal ↔ a ∈ legal)
    (hf : (w '' legal).Finite) (hs : ∀ a ∈ legal, 0 < w a ∧ w a < 1)
    (hz : ∀ a ∉ legal, w a = 0) :
    (∀ (g : G) (a : A), average G w (g • a) = average G w a) ∧
    (∀ a ∉ legal, average G w a = 0) ∧
    ((average G w) '' legal).Finite ∧
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1/2 ∧ ∀ a ∈ legal, ε ≤ average G w a ∧ average G w a ≤ 1-ε := by
  obtain ⟨ε,hε,hhalf,h⟩ := finite_slack w legal hf hs
  refine ⟨average_invariant G w,?_,average_finite G w legal (fun g a => (hl g a).mpr) hf,
    ε,hε,hhalf,?_⟩
  · exact fun a ha => average_zero G w a (fun g => hz _ (mt (hl g a).mp ha))
  · exact fun a ha => average_bounds G w a (fun g => h _ ((hl g a).mpr ha))

end Rounding.Neutral
