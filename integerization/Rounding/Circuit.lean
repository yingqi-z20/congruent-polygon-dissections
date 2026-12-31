module

public import Rounding.CircuitSeries

@[expose] public section

/-! Reduction of the closed-walk input in Lemma E to local balanced changes.
The finite window contains every step of every walk meeting the query. Other
walks may be discarded in their entirety, so no boundary terms appear. -/

noncomputable section
namespace Rounding.Graph
open scoped Classical
open CircuitSeries

variable {V E : Type} {G : Graph V E} {d B k : ℕ} {M : ℝ} {z : E → ℝ}

/-- A family can be indexed in any universe. The length and congestion are
the only bounds required on its walks and weights. -/
theorem local_of_circuit_series {ι : Type*} {p : ι → List (E × Bool)} {a : ι → ℝ}
    (A : Atlas G d B)
    (hc : ∀ i, G.Circuit (p i) ∧ (p i).length ≤ k)
    (hz : ∀ e, HasSum (fun i => a i * net (p i) e) (z e))
    (hm : ∀ e, ∃ m : ℝ, HasSum (fun i => |a i| * uses (p i) e) m ∧ m ≤ M) :
    A.Local (B*k) M z := by
  intro c s
  let S := s.biUnion fun e =>
    (box (A.π c (G.src e)) (B*k)).biUnion fun u => (A.fiber c u).biUnion A.star
  have include_edge {e f} (he : e ∈ s)
      (hf : A.π c (G.src f) ∈ box (A.π c (G.src e)) (B*k)) : f ∈ S := by
    refine Finset.mem_biUnion.mpr ⟨e,he,Finset.mem_biUnion.mpr ⟨_,hf,?_⟩⟩
    exact Finset.mem_biUnion.mpr ⟨G.src f, (A.mem_fiber ..).mpr rfl, (A.mem_star ..).mpr (.inl rfl)⟩
  refine ⟨S, fun e => ∑ U ∈ S.powerset, block p a U e, ?_, ?_, ?_⟩
  · exact fun e he => include_edge he (by simp; intro i; positivity)
  · refine Packed.of_finset S.powerset (block p a) ?_ ?_ (fun _ _ => rfl)
      (fun e _ => blocks_charge hz S e (hm e))
    · exact fun _ hu => block_bal hz (fun i => (hc i).1) (Finset.mem_powerset.mp hu)
    · exact fun _ _ _ _ _ _ he hf => block_span hc A c he hf
  · intro e he
    apply blocks_eq hz
    intro i hi f hf
    exact include_edge he ((hc i).1.span A (hc i).2 c hi hf)

theorem CircuitSum.localize (h : G.CircuitSum k M z) (A : Atlas G d B) :
    A.Local (B*k) M z := by
  obtain ⟨ι,p,a,hc,hz,hm⟩ := h
  exact local_of_circuit_series A hc hz hm

/-- For a finite family, ordinary sums suffice. -/
theorem CircuitSum.of_fintype {ι : Type} [Fintype ι] (p : ι → List (E × Bool)) (a : ι → ℝ)
    (hc : ∀ i, G.Circuit (p i) ∧ (p i).length ≤ k)
    (hz : ∀ e, ∑ i, a i * net (p i) e = z e)
    (hm : ∀ e, ∑ i, |a i| * uses (p i) e ≤ M) : G.CircuitSum k M z := by
  refine ⟨ι,p,a,hc,?_,fun e => ⟨_,hasSum_fintype _,hm e⟩⟩
  intro e
  rw [← hz e]
  exact hasSum_fintype _

/-- Bounding just the finite partial charges implies summability of both
the signed and the unsigned series, even for an uncountable family. -/
theorem CircuitSum.of_bounded {ι : Type} (p : ι → List (E × Bool)) (a : ι → ℝ)
    (hc : ∀ i, G.Circuit (p i) ∧ (p i).length ≤ k)
    (hz : ∀ e, ∑' i, a i * net (p i) e = z e)
    (hm : ∀ e, ∀ I : Finset ι, ∑ i ∈ I, |a i| * uses (p i) e ≤ M) :
    G.CircuitSum k M z := by
  have hs (e : E) : Summable (fun i => |a i| * uses (p i) e) :=
    summable_of_sum_le (fun i => mul_nonneg (abs_nonneg _) (Nat.cast_nonneg _)) (hm e)
  refine ⟨ι,p,a,hc,?_,fun e => ⟨_,(hs e).hasSum,(hs e).tsum_le_of_sum_le (hm e)⟩⟩
  intro e
  rw [← hz e]
  apply Summable.hasSum
  apply Summable.of_abs
  apply (hs e).of_nonneg_of_le (fun i => abs_nonneg _)
  intro i
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (abs_net_le _ _) (abs_nonneg _)

theorem CircuitSum.bound (h : G.CircuitSum k M z) (e : E) : |z e| ≤ M := by
  obtain ⟨ι,p,a,_,hz,hm⟩ := h
  obtain ⟨m,hs,hM⟩ := hm e
  have hle (i : ι) : |a i * net (p i) e| ≤ |a i| * uses (p i) e := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_net_le _ _) (abs_nonneg _)
  exact (abs_le'.mpr
    ⟨hasSum_le (fun i => (le_abs_self _).trans (hle i)) (hz e) hs,
     hasSum_le (fun i => (neg_le_abs _).trans (hle i)) (hz e).neg hs⟩).trans hM

end Rounding.Graph
