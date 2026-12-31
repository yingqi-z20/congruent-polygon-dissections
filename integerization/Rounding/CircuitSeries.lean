module

public import Rounding.CircuitBasic

@[expose] public section

/-! Group a family of walks by the sets of edges they traverse. There are
only finitely many possible sets inside a fixed finite window, even when a
walk is repeated infinitely often. The resulting blocks remain balanced and
their congestion is bounded before any cancellation within a block. -/

noncomputable section
namespace Rounding.Graph.CircuitSeries
open scoped Classical

variable {ι : Type*} {V E : Type} {G : Graph V E} {S U : Finset E} {d B k : ℕ}
variable {p : ι → List (E × Bool)} {a : ι → ℝ} {z : E → ℝ} {M : ℝ}

def part (p : ι → List (E × Bool)) (a : ι → ℝ) (U : Finset E) (e : E) (i : ι) : ℝ :=
  if traceSet (p i) = U then a i * net (p i) e else 0

def block (p : ι → List (E × Bool)) (a : ι → ℝ) (U : Finset E) (e : E) : ℝ :=
  ∑' i, part p a U e i

variable (hz : ∀ e, HasSum (fun i => a i * net (p i) e) (z e))
include hz

theorem block_sum (U : Finset E) (e : E) :
    HasSum (part p a U e) (block p a U e) := by
  apply Summable.hasSum
  refine ((hz e).summable.indicator {i | traceSet (p i) = U}).congr ?_
  intro i
  simp only [Set.indicator, Set.mem_ofPred_eq, part]

theorem block_bal (hc : ∀ i, G.Circuit (p i)) (hu : U ⊆ S) :
    G.Bal S (block p a U) := by
  intro q
  have hs := hasSum_sum (s := S)
    (f := fun e i => part p a U e i * (q (G.dst e) - q (G.src e)))
    (a := fun e => block p a U e * (q (G.dst e) - q (G.src e)))
    (fun e _ => (block_sum hz U e).mul_right _)
  apply hs.unique
  apply hasSum_zero.congr_fun
  intro i
  by_cases hi : traceSet (p i) = U
  · have hb := (hc i).bal (S := S) (hi ▸ hu)
    simp only [part, hi, ite_eq_left, mul_assoc, ← Finset.mul_sum, hb q, mul_zero]
  · simp [part, hi]

theorem blocks_eq (e : E) (hs : ∀ i, e ∈ traceSet (p i) → traceSet (p i) ⊆ S) :
    ∑ U ∈ S.powerset, block p a U e = z e := by
  have hh := hasSum_sum (s := S.powerset) (f := fun U => part p a U e)
    (a := fun U => block p a U e) (fun U _ => block_sum hz U e)
  apply hh.unique
  apply (hz e).congr_fun
  intro i
  simp only [part, Finset.sum_ite_eq, Finset.mem_powerset]
  by_cases hi : traceSet (p i) ⊆ S
  · exact ite_eq_left hi
  · have h : net (p i) e = 0 := by
      by_contra hh'
      exact hi (hs i (net_mem hh'))
    simp [h]

theorem blocks_charge (S : Finset E) (e : E)
    (h : ∃ m : ℝ, HasSum (fun i => |a i| * uses (p i) e) m ∧ m ≤ M) :
    ∑ U ∈ S.powerset, |block p a U e| ≤ M := by
  obtain ⟨m, hm, hM⟩ := h
  have hu (U : Finset E) : |block p a U e| ≤ ∑' i, |part p a U e i| := by
    have h₁ := block_sum hz U e
    have h₂ := h₁.summable.abs.hasSum
    exact abs_le'.mpr ⟨hasSum_le (fun i => le_abs_self _) h₁ h₂,
      hasSum_le (fun i => neg_le_abs _) h₁.neg h₂⟩
  have hs := hasSum_sum (s := S.powerset) (f := fun U i => |part p a U e i|)
    (a := fun U => ∑' i, |part p a U e i|)
    (fun U _ => (block_sum hz U e).summable.abs.hasSum)
  refine (Finset.sum_le_sum (fun U _ => hu U)).trans ((hasSum_le ?_ hs hm).trans hM)
  intro i
  simp only [part, abs_ite, abs_zero, Finset.sum_ite_eq]
  split
  · rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_net_le _ _) (abs_nonneg _)
  · positivity

omit hz

theorem block_mem {e : E} (h : block p a U e ≠ 0) :
    (∃ i, traceSet (p i) = U) ∧ e ∈ U := by
  have h' : ∃ i, part p a U e i ≠ 0 := by
    by_contra! he
    exact h (by simp [block, he])
  obtain ⟨i,hi⟩ := h'
  by_cases hu : traceSet (p i) = U
  · refine ⟨⟨i,hu⟩, ?_⟩
    rw [← hu]
    apply net_mem
    intro he
    exact hi (by simp [part, he])
  · exact (hi (by simp [part, hu])).elim

theorem block_span (hc : ∀ i, G.Circuit (p i) ∧ (p i).length ≤ k)
    (A : Atlas G d B) (c : V) {e f : E}
    (he : block p a U e ≠ 0) (hf : block p a U f ≠ 0) :
    A.π c (G.src f) ∈ box (A.π c (G.src e)) (B*k) := by
  obtain ⟨⟨i,rfl⟩,hi⟩ := block_mem he
  exact (hc i).1.span A (hc i).2 c hi (block_mem hf).2

end Rounding.Graph.CircuitSeries
