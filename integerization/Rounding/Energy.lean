module

public import Rounding.EnergyEstimate
public import Rounding.EnergyPotential

/-! A finite-window cost bound for any minimizing integral flow.

The measured columns vanish off core-to-core edges. Their ℓ¹ norms are
at most C and their individual entries have absolute value at most J.
A potential absorbs the cost of paths of arbitrary length, using only the
charged diameter D and a positive integer segment length ℓ. -/

@[expose] public section

noncomputable section
namespace Rounding.Graph
open scoped Classical

variable {V E I : Type} (G : Graph V E)

theorem potential_sum {s : Finset E} {h c : E → ℝ} {R M : ℝ}
    (hbal : G.Bal s h) (hmass : ∑ e ∈ s, |h e| ≤ M) (hR : 0 ≤ R)
    (φ : V → ℝ) (hφ : ∀ e ∈ s.filter (fun e => h e ≠ 0),
      direction h e * c e +
        (φ ((G.orient h).dst e) - φ ((G.orient h).src e)) ≤ R) :
    ∑ e ∈ s, h e * c e ≤ M * R := by
  have he (e : E) : |h e| * direction h e = h e := by
    by_cases hn : h e < 0
    · simp [direction, hn, abs_of_neg hn]
    · simp [direction, hn, abs_of_nonneg (le_of_not_gt hn)]
  calc
    _ = (∑ e ∈ s, h e * c e) + ∑ e ∈ s, h e * (φ (G.dst e) - φ (G.src e)) := by
      rw [hbal φ, add_zero]
    _ ≤ ∑ e ∈ s, |h e| * R := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro e hes
      by_cases hn : h e = 0
      · simp [hn]
      have ht := mul_le_mul_of_nonneg_left
        (hφ e (Finset.mem_filter.mpr ⟨hes, hn⟩)) (abs_nonneg (h e))
      rw [← direction_delta, mul_add, ← mul_assoc, ← mul_assoc, he] at ht
      exact ht
    _ ≤ M * R := by
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right hmass hR

theorem energy_cost {s : Finset E} {f lo hi F g₀ : E → ℝ} {A : I → E → ℝ}
    {T : Finset I} {q : Finset V} {C J P D M : ℝ} {ℓ : ℕ}
    (hl : IsIntOn s lo) (hh : IsIntOn s hi)
    (hmin : G.Minimizes s f lo hi A T F)
    (hbal : G.Bal s (g₀-f)) (hg : ∀ e ∈ s, lo e ≤ g₀ e ∧ g₀ e ≤ hi e)
    (hA : ∀ e ∈ s, ∑ i ∈ T, |A i e| ≤ C)
    (ha : ∀ i ∈ T, ∀ e ∈ s, |A i e| ≤ J)
    (hzero : ∀ e ∈ s, ¬G.inner q e → ∀ i ∈ T, A i e = 0)
    (hH : ∀ i ∈ T, |H s A i (F-f)| ≤ P)
    (hpath : ∀ x ∈ q, ∀ y ∈ q, ∃ p : List E,
      (G.orient (F-g₀)).Walk (s.filter fun e => (F-g₀) e ≠ 0) x y p ∧ (G.count q p : ℝ) ≤ D)
    (hmass : ∑ e ∈ s, |(F-g₀) e| ≤ M)
    (hC : 0 ≤ C) (hJ : 0 ≤ J) (hP : 0 ≤ P) (hD : 0 ≤ D) (hℓ : 0 < ℓ) (hDℓ : D ≤ ℓ) :
    ∑ i ∈ T, H s A i (F-f) * H s A i (F-g₀) ≤ C * M * (2 * J * ℓ + P * D / ℓ) := by
  let h := F-g₀
  let t := s.filter (fun e => h e ≠ 0)
  let c (e : E) := direction h e * cost s A T (F-f) e
  let R := C * (2 * J * (ℓ : ℝ) + P * D / ℓ)
  have hR : 0 ≤ R := by unfold R; positivity
  have eR : C * J / 2 * (2 * (ℓ : ℝ))^2 + C * P * D = R * ℓ := by
    unfold R
    rw [mul_assoc C _ (ℓ : ℝ), add_mul, div_mul_cancel₀ _ (by positivity)]
    ring
  have hsub : t ⊆ s := Finset.filter_subset _ _
  have hc (e : E) (he : e ∈ t) : |c e| ≤ C * P := by
    unfold c
    rw [abs_mul, abs_direction, one_mul]
    exact cost_bound hA hH hP e (hsub he)
  have hz (e : E) (he : e ∈ t) (hn : ¬(G.orient h).inner q e) : c e = 0 := by
    rw [orient_inner] at hn
    have he' := hzero e (hsub he) hn
    unfold c cost
    rw [Finset.sum_eq_zero (fun i hi => by rw [he' i hi, mul_zero]), mul_zero]
  have hd (x : V) (hx : x ∈ q) (y : V) (hy : y ∈ q) :
      ∃ p : List E, (G.orient h).Walk t x y p ∧
        ((G.orient h).count q p : ℝ) ≤ D := by
    obtain ⟨p,hp,hm⟩ := hpath x hx y hy
    exact ⟨p,hp,by rw [orient_count]; exact hm⟩
  have hclosed (x : V) (p : List E) (hp : (G.orient h).Walk t x x p) :
      toll c p ≤ C * J / 2 * ((G.orient h).count q p : ℝ)^2 := by
    refine closed_quadratic (by positivity) ?_ hp
    intro u r hr hnd
    rw [orient_count]
    exact cycle_cost hl hh hmin hg hA ha hzero hJ hr hnd
  have hs (x y : V) (p : List E) (hp : (G.orient h).Walk t x y p)
      (hm : (G.orient h).count q p ≤ ℓ) : toll c p ≤ R * ℓ := by
    rw [← eR]
    exact short_cost (by positivity) (by positivity) hD hDℓ hc hz hd hclosed hp hm
  obtain ⟨φ, hφ⟩ := cost_potential hℓ hR hs
  have hb : G.Bal s h := by
    simpa only [sub_sub_sub_cancel_right] using sub_balanced hmin.legal.2.1 hbal
  rw [cost_sum]
  exact (G.potential_sum hb hmass hR φ hφ).trans_eq (by unfold R; ring)

end Rounding.Graph
