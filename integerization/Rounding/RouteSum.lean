module

public import Rounding.RouteData

@[expose] public section

/-! Sum anchored integral currents at the actual source of each labelled
edge. For incoming edges, shifting every offset by its label's displacement
puts all contributions to a target on a common set of anchors. -/

noncomputable section
namespace Rounding.Pattern
open scoped Classical

variable {Γ : AddSubgroup ℂ} {I S T : Type}
variable {D U : Set ℂ} {r : Finset Γ} {u : ℂ → I → Γ → ℤ}

private theorem sub_mem (hd : ∀ z ∈ D, ∀ a : Γ, z + (a : ℂ) ∈ D)
    {x : ℂ} (hx : x ∈ D) (a : Γ) : x - (a : ℂ) ∈ D := by
  simpa only [AddSubgroup.coe_neg, sub_eq_add_neg] using hd x hx (-a)

private def total (r : Finset Γ) (u : ℂ → I → Γ → ℤ) (i : I) (x : ℂ) : ℤ :=
  ∑ a ∈ r, u (x-(a : ℂ)) i a

private theorem total_tests (hd : ∀ z ∈ D, ∀ a : Γ, z + (a : ℂ) ∈ D)
    (hp : ∀ i a, Piecewise D (fun z => u z i a)) (r : Finset Γ) (i : I) :
    Piecewise D (total r u i) := by
  induction r using Finset.induction_on with
  | empty => exact ⟨∅, fun _ _ _ _ _ => by simp [total]⟩
  | @insert a r ha ih =>
    let g : ℂ →ᵃ[ℝ] ℂ := AffineMap.id ℝ ℂ -ᵥ AffineMap.const ℝ ℂ (a : ℂ)
    have hg : Set.MapsTo g D D := fun _ hx => sub_mem hd hx a
    have ht : Piecewise D (fun x => u (x - (a : ℂ)) i a) := (hp i a).comp_affine g hg
    have e : total (insert a r) u i = fun x => u (x - (a : ℂ)) i a + total r u i x := by
      funext x
      rw [total, Finset.sum_insert ha]
      rfl
    rw [e]
    exact ht.map₂ ih (· + ·)

private theorem total_shift (hd : ∀ z ∈ D, ∀ a : Γ, z + (a : ℂ) ∈ D)
    (hs : ∀ z ∈ D, ∀ i a, u z i a ≠ 0 → a ∈ r)
    (x : ℂ) (hx : x ∈ D) (i : I) (w : Γ) (R : Finset Γ)
    (hR : ∀ a ∈ r, a+w ∈ R) :
    total r u i (x-(w : ℂ)) = ∑ c ∈ R, u (x-(c : ℂ)) i (c-w) := by
  unfold total
  apply Finset.sum_of_injOn (fun a : Γ => a+w) (fun _ _ _ _ h => add_right_cancel h)
    (fun a ha => hR a ha)
  · intro c _ hc
    by_contra h
    exact hc ⟨c-w, hs _ (sub_mem hd hx c) i (c-w) h, sub_add_cancel c w⟩
  · intro a _
    rw [AddSubgroup.coe_add, add_sub_cancel_right, sub_sub, add_comm (w : ℂ)]

private theorem label_balance [Fintype I] {L : Type}
    (hd : ∀ z ∈ D, ∀ a : Γ, z + (a : ℂ) ∈ D)
    (hs : ∀ z ∈ D, ∀ i a, u z i a ≠ 0 → a ∈ r)
    (hz : ∀ z ∈ D, z ∉ U → u z = 0)
    (label : I → L) (w : I → Γ) (l : L) (b : Γ)
    (hl : ∀ z ∈ D, z ∈ U → ∀ j a,
      (∑ i, if label i = j then u z i (a - w i) else 0) =
        if j = l ∧ a = b then 1 else 0)
    (j : L) (x : ℂ) (hx : x ∈ D) :
    (∑ i, if label i = j then (total r u i (x-(w i : ℂ)) : ℝ) else 0) =
      if j = l ∧ x-(b : ℂ) ∈ U then 1 else 0 := by
  let R := insert b (Finset.univ.biUnion fun i => r.image (fun a => a + w i))
  have hR (i : I) (a : Γ) (ha : a ∈ r) : a+w i ∈ R :=
    Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr
      ⟨i, Finset.mem_univ i, Finset.mem_image_of_mem _ ha⟩)
  have h : (∑ i, if label i = j then total r u i (x-(w i : ℂ)) else 0) =
      if j = l ∧ x-(b : ℂ) ∈ U then 1 else 0 := by
    calc
      _ = ∑ i, ∑ a ∈ R,
          if label i = j then u (x-(a : ℂ)) i (a-w i) else 0 := by
        refine Finset.sum_congr rfl ?_
        intro i _
        rw [total_shift hd hs x hx i (w i) R (hR i), Finset.sum_ite_irrel, Finset.sum_const_zero]
      _ = _ := by
        rw [Finset.sum_comm, Finset.sum_eq_single_of_mem b (show b ∈ R from Finset.mem_insert_self ..)]
        · by_cases hb : x-(b : ℂ) ∈ U
          · rw [hl _ (sub_mem hd hx b) hb]
            simp [hb]
          · simp [hz _ (sub_mem hd hx b) hb, hb]
        · intro a _ ha
          by_cases hu : x-(a : ℂ) ∈ U
          · rw [hl _ (sub_mem hd hx a) hu]
            simp [ha]
          · simp [hz _ (sub_mem hd hx a) hu]
  simpa only [Int.cast_sum, Int.cast_ite, Int.cast_zero, Int.cast_one]
    using congrArg (Int.cast (R := ℝ)) h

/-- Sum the integral currents from all allowed anchors. A common finite
offset set is used for each incident-edge sum. Inserting the distinguished
offset makes the proof valid also for an empty support. -/
theorem sum_current (P : Pattern Γ I S T) [Fintype I] {D U : Set ℂ}
    {s : S} {t : T} {b : Γ} {r : Finset Γ}
    (hd : ∀ z ∈ D, ∀ a : Γ, z + (a : ℂ) ∈ D) (u : ℂ → I → Γ → ℤ)
    (hp : ∀ i a, Piecewise D (fun z => u z i a))
    (hu : ∀ z ∈ D, z ∈ U → P.LocalCurrent r z s t b (u z))
    (hz : ∀ z ∈ D, z ∉ U → u z = 0) :
    ∃ f, P.PairCurrent D U s t b f := by
  have support (z) (h : z ∈ D) (i) (a) (hne : u z i a ≠ 0) :
      a ∈ r ∧ z + (a : ℂ) ∈ P.legal i := by
    by_cases hU : z ∈ U
    · exact (hu z h hU).support i a hne
    · exact (hne (by rw [hz z h hU]; rfl)).elim
  have hs := fun z h i a hne => (support z h i a hne).1
  refine ⟨fun i x => (total r u i x : ℝ), ?_, ?_, ?_, ?_, ?_⟩
  · exact fun i => (total_tests hd hp r i).map (Int.cast (R := ℝ))
  · exact fun i x _ => ⟨_,rfl⟩
  · intro i x hx hi
    apply Int.cast_eq_zero.mpr
    apply Finset.sum_eq_zero
    intro a _
    by_contra h
    have he := (support _ (sub_mem hd hx a) i a h).2
    exact hi (by simpa only [sub_add_cancel] using he)
  · intro s' x hx
    have h := label_balance hd hs hz P.src (fun _ => 0) s 0
      (fun z h hU j a => by simpa only [sub_zero] using (hu z h hU).out j a) s' x hx
    simpa only [AddSubgroup.coe_zero, sub_zero] using h
  · exact label_balance hd hs hz P.dst P.v t b (fun z h hU => (hu z h hU).inp)

end Rounding.Pattern
