module

public import Rounding.Moment
public import Rounding.MeasureBounds

@[expose] public section

/-! Transfer the displacement bound to core edges. There are two errors:
the pointwise correction from y to the feasible real flow, and the
contribution of the excluded edges. All tests may overlap. -/

noncomputable section
namespace Rounding.Graph
open scoped Classical

variable {V E : Type} {G : Graph V E} {d B r R : ℕ} {M η : ℝ}
    {s : Finset E} {π : V → Grid d} {f y g₀ z : E → ℝ}

theorem Packed.full_total (h : G.Packed s π R M z)
    (hB : ∀ e ∈ s, π (G.dst e) ∈ box (π (G.src e)) B)
    (hM : 0 ≤ M) (hR : R ≤ r) (hr : 0 < r)
    (T : Finset (Grid d × Fin d)) :
    (∑ i ∈ T, |H s (G.fullMeasure π r) i z|) ≤
      (s.card : ℝ) * B * d * M * (d * (4*R) * (2*R+1)^d : ℝ) * (vol d r : ℝ) / r := by
  have ht : T ⊆ T.image Prod.fst ×ˢ (Finset.univ : Finset (Fin d)) := by
    intro i hi
    exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hi,Finset.mem_univ _⟩
  apply (Finset.sum_le_sum_of_subset_of_nonneg ht (fun _ _ _ => abs_nonneg _)).trans
  rw [Finset.sum_product]
  simp only [← G.moment_full]
  exact h.moment_bound hB hM hR hr _

theorem full_total_bound (hB : ∀ e ∈ s, π (G.dst e) ∈ box (π (G.src e)) B)
    (hz : ∀ e ∈ s, |z e| ≤ η) (r : ℕ) (T : Finset (Grid d × Fin d)) :
    (∑ i ∈ T, |H s (G.fullMeasure π r) i z|) ≤
      (s.card : ℝ) * B * d * η * vol d r := by
  rcases s.eq_empty_or_nonempty with he|⟨e,he⟩
  · simp [he,H]
  have hη := (abs_nonneg _).trans (hz e he)
  apply (sum_abs_H hη hz (fun e he => G.fullMeasure_sum_abs π T r B e (hB e he))).trans
  exact le_of_eq (by ring)

private theorem measure_split (G : Graph V E) (s : Finset E) (q : Finset V)
    (π : V → Grid d) (r : ℕ) (f y g₀ : E → ℝ) (i : Grid d × Fin d) :
    |H s (G.measure q π r) i (g₀-f)| ≤
      |H s (G.fullMeasure π r) i (y-f)| + |H s (G.fullMeasure π r) i (g₀-y)| +
        |H (s.filter (fun e => ¬ G.inner q e)) (G.fullMeasure π r) i (g₀-f)| := by
  have h := G.moment_sub_measure s q π r (g₀-f) i
  rw [G.moment_full] at h
  have hh : H s (G.fullMeasure π r) i (g₀-f) =
      H s (G.fullMeasure π r) i (y-f) + H s (G.fullMeasure π r) i (g₀-y) := by
    rw [H_sub,H_sub,H_sub]
    ring
  rw [hh] at h
  rw [eq_sub_of_add_eq ((add_comm _ _).trans (sub_eq_iff_eq_add.mp h).symm)]
  exact (abs_sub _ _).trans (add_le_add_left (abs_add_le _ _) _)

theorem Packed.moment_total (h : G.Packed s π R M (y-f))
    (hB : ∀ e ∈ s, π (G.dst e) ∈ box (π (G.src e)) B)
    (hM : 0 ≤ M) (hR : R ≤ r) (hr : 0 < r)
    (he : ∀ e ∈ s, |g₀ e-y e| ≤ η)
    (hg : ∀ e ∈ s, |g₀ e-f e| ≤ 2*(B:ℝ))
    (q : Finset V) (T : Finset (Grid d × Fin d)) :
    (∑ i ∈ T, |H s (G.measure q π r) i (g₀-f)|) ≤
      (s.card : ℝ) * B * d * M * (d * (4*R) * (2*R+1)^d : ℝ) * (vol d r : ℝ) / r +
      (s.card : ℝ) * B * d * η * vol d r +
      ((s.filter (fun e => ¬ G.inner q e)).card : ℝ) * B * d * (2*B) * vol d r := by
  let a := s.filter (fun e => ¬ G.inner q e)
  have ha : a ⊆ s := Finset.filter_subset _ _
  have hu := h.full_total hB hM hR hr T
  have hv := full_total_bound (z := g₀-y) (η := η) hB he r T
  have hw := full_total_bound (s := a) (z := g₀-f) (η := 2*(B:ℝ))
    (fun e h => hB e (ha h)) (fun e h => hg e (ha h)) r T
  apply (Finset.sum_le_sum (fun i (_ : i ∈ T) => measure_split G s q π r f y g₀ i)).trans
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib]
  exact add_le_add (add_le_add hu hv) hw

end Rounding.Graph
