module

public import Rounding.Trip

@[expose] public section

/-! Finite convex mixtures of closed-walk decompositions. We retain the
original indices on each branch of a disjoint union. In particular, every
branch may itself be an infinite unconditionally summable family. -/

noncomputable section
namespace Rounding.Graph.CircuitSum
open scoped Classical

variable {V E : Type} {G : Graph V E} {k : ℕ} {M N : ℝ} {u v : E → ℝ}

theorem zero (G : Graph V E) (k : ℕ) : G.CircuitSum k 0 0 := by
  exact of_fintype (fun _ : Fin 0 => []) (fun _ => 0) (fun i => Fin.elim0 i)
    (fun _ => by simp) (fun _ => by simp)

theorem add (h : G.CircuitSum k M u) (h' : G.CircuitSum k N v) :
    G.CircuitSum k (M+N) (u+v) := by
  obtain ⟨ι,p,a,hp,ha,hm⟩ := h
  obtain ⟨κ,q,b,hq,hb,hn⟩ := h'
  refine ⟨ι ⊕ κ, Sum.elim p q, Sum.elim a b, ?_, ?_, ?_⟩
  · rintro (i | j)
    · exact hp i
    · exact hq j
  · intro e
    exact HasSum.sum (f := fun i => Sum.elim a b i * net (Sum.elim p q i) e) (ha e) (hb e)
  · intro e
    obtain ⟨m,h₁,h₂⟩ := hm e
    obtain ⟨n,h₃,h₄⟩ := hn e
    exact ⟨m+n, HasSum.sum (f := fun i => |Sum.elim a b i| * uses (Sum.elim p q i) e)
      h₁ h₃, add_le_add h₂ h₄⟩

theorem smul (h : G.CircuitSum k M u) (w : ℝ) :
    G.CircuitSum k (|w| * M) (fun e => w * u e) := by
  obtain ⟨ι,p,a,hp,ha,hm⟩ := h
  refine ⟨ι,p,fun i => w * a i,hp,?_,?_⟩
  · intro e
    simpa only [mul_assoc] using (ha e).mul_left w
  · intro e
    obtain ⟨m,he,hle⟩ := hm e
    refine ⟨|w| * m, ?_, mul_le_mul_of_nonneg_left hle (abs_nonneg _)⟩
    simpa only [abs_mul, mul_assoc] using he.mul_left |w|

theorem weighted {ι : Type*} (s : Finset ι) (w : ι → ℝ) (u : ι → E → ℝ)
    (h : ∀ i ∈ s, G.CircuitSum k M (u i)) :
    G.CircuitSum k ((∑ i ∈ s, |w i|) * M) (fun e => ∑ i ∈ s, w i * u i e) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, zero_mul]
    exact zero G k
  | @insert i s hi ih =>
    have h₁ := (h i (Finset.mem_insert_self i s)).smul (w i)
    have h₂ := ih (fun j hj => h j (Finset.mem_insert_of_mem hj))
    simp only [Finset.sum_insert hi, add_mul]
    exact h₁.add h₂

/-- The common length and congestion bounds are unchanged by a finite
convex mixture, regardless of the cardinality of the component families. -/
theorem mixture {ι : Type*} (s : Finset ι) (w : ι → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i)
    (hs : ∑ i ∈ s, w i = 1) (u : ι → E → ℝ) (h : ∀ i ∈ s, G.CircuitSum k M (u i)) :
    G.CircuitSum k M (fun e => ∑ i ∈ s, w i * u i e) := by
  have hsum : (∑ i ∈ s, |w i|) = 1 :=
    (Finset.sum_congr rfl (fun i hi => abs_of_nonneg (hw i hi))).trans hs
  simpa only [hsum, one_mul] using weighted s w u h

end Rounding.Graph.CircuitSum
