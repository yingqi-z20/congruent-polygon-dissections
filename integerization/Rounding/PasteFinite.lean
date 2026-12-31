module

public import Rounding.Local

@[expose] public section

/-! Finite extension and disjoint pasting of local circulation decompositions.
Zero extension is applied to every summand before the families are combined. -/

noncomputable section
namespace Rounding.Graph.Packed
open scoped Classical

variable {V E : Type} {G : Graph V E} {d R : ℕ} {π : V → Grid d}
  {M : ℝ} {z : E → ℝ} {S T : Finset E}

private theorem extend_bal (hb : G.Bal S z) (hs : S ⊆ T) :
    G.Bal T (fun e => if e ∈ S then z e else 0) := by
  intro p
  dsimp only
  rw [← Finset.sum_subset hs]
  · refine Eq.trans ?_ (hb p)
    exact Finset.sum_congr rfl fun e he => by rw [ite_eq_left he]
  · intro e _ he
    rw [ite_eq_right he, zero_mul]

private theorem inside {P : Prop} [Decidable P] {x : ℝ}
    (h : (if P then x else 0) ≠ 0) : P ∧ x ≠ 0 := by
  split at h
  · exact ⟨by assumption, h⟩
  · contradiction

theorem extend_zero (h : G.Packed S π R M z) (hs : S ⊆ T) (hm : 0 ≤ M) :
    G.Packed T π R M (fun e => if e ∈ S then z e else 0) := by
  obtain ⟨n, a, hb, hl, ht, ha⟩ := h
  refine ⟨n, fun i e => if e ∈ S then a i e else 0, fun i => extend_bal (hb i) hs, ?_, ?_, ?_⟩
  · intro i e _ f _ he hf
    obtain ⟨he', hne⟩ := inside he
    obtain ⟨hf', hnf⟩ := inside hf
    exact hl i e he' f hf' hne hnf
  · intro e _
    by_cases he : e ∈ S
    · simpa only [ite_eq_left he] using ht e he
    · simp [he]
  · intro e _
    by_cases he : e ∈ S
    · simpa only [ite_eq_left he] using ha e he
    · simpa [he] using hm

/-- Each edge belongs to one summand family at most. Evaluating the total
and its absolute charge therefore gives the original bounds, regardless
of the number of participating windows. -/
theorem disjoint_union {ι : Type} [Fintype ι] (S : ι → Finset E)
    (hd : ∀ i j, i ≠ j → Disjoint (S i) (S j)) (h : ∀ i, G.Packed (S i) π R M z) :
    G.Packed (Finset.univ.biUnion S) π R M z := by
  unfold Packed at h
  choose n a hb hl ht ha using h
  let b (j : Σ i, Fin (n i)) (e : E) : ℝ := if e ∈ S j.1 then a j.1 j.2 e else 0
  have restrict (f : ℝ → ℝ) (hf : f 0 = 0) (e : E) (i : ι) (hi : e ∈ S i) :
      ∑ j, f (b j e) = ∑ k, f (a i k e) := by
    rw [Fintype.sum_sigma, Finset.sum_eq_single i]
    · simp [b, hi]
    · intro j _ hji
      have hj : e ∉ S j := Finset.disjoint_left.mp (hd i j (Ne.symm hji)) hi
      simp [b, hj, hf]
    · simp
  refine of_fintype b ?_ ?_ ?_ ?_
  · intro j
    exact extend_bal (hb j.1 j.2)
      (fun e he => Finset.mem_biUnion.mpr ⟨j.1, Finset.mem_univ _, he⟩)
  · intro j e _ f _ he hf
    unfold b at he hf
    obtain ⟨he', hne⟩ := inside he
    obtain ⟨hf', hnf⟩ := inside hf
    exact hl j.1 j.2 e he' f hf' hne hnf
  · intro e he
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp he
    exact (restrict id rfl e i hi).trans (ht i e hi)
  · intro e he
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp he
    exact (restrict abs abs_zero e i hi).le.trans (ha i e hi)

end Rounding.Graph.Packed
