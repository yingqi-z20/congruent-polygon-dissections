module
public import Hepta.Fourier

@[expose] public section
noncomputable section
namespace Hepta.Diagram
open Function Finset Matrix Module Complex
open scoped ComplexConjugate
variable {g : Fin 5 → Placement} {m : ℕ} [NeZero m] (D : Diagram g m)

theorem nonsingular {f : Deck m → ℂ} (hf : D.angular ℂ *ᵥ f = 0)
    {k : ℕ} (hn : ¬D.Sing k) : coord k false f = 0 := by
  obtain ⟨h,h'⟩ := D.rows hf k
  rw [sing_iff] at hn
  apply (mul_eq_zero.mp (show
    (D.sumAt k false * conj (D.sumAt k false) - D.sumAt k true * conj (D.sumAt k true)) *
      coord k false f = 0 by
        linear_combination D.sumAt k false * h - conj (D.sumAt k true) * h')).resolve_left
  exact sub_ne_zero.mpr hn

theorem simple {f : Deck m → ℂ} (hf : D.angular ℂ *ᵥ f = 0)
    {k : ℕ} (hn : ¬D.Double k) (he : coord k false f = 0) : coord k true f = 0 := by
  obtain ⟨h,h'⟩ := D.rows hf k
  rw [he,mul_zero,zero_add] at h h'
  by_contra he'
  exact hn ⟨(mul_eq_zero.mp h').resolve_right he',
    (map_eq_zero_iff _ (starRingEnd ℂ).injective).mp ((mul_eq_zero.mp h).resolve_right he')⟩

/-- At a simple singular frequency only the first coordinate is needed.
A zero block can contribute a second one. -/
theorem upper (s t : Finset (Fin m))
    (hs : ∀ j : Fin m, D.Sing j.val → j ∈ s)
    (ht : ∀ j : Fin m, D.Double j.val → j ∈ t) :
    nullity (D.angular ℂ) ≤ s.card + t.card := by
  classical
  let K := LinearMap.ker (D.angular ℂ).mulVecLin
  let v : (↥s ⊕ ↥t) → ((Deck m → ℂ) →ₗ[ℂ] ℂ) :=
    Sum.elim (fun i => coord i.val.val false) (fun i => coord i.val.val true)
  let u := (LinearMap.pi v).comp K.subtype
  have hi : Injective u := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro f he
    have hf : D.angular ℂ *ᵥ f.val = 0 := f.property
    have h₀ (j : Fin m) : coord j.val false f.val = 0 := by
      by_cases h : D.Sing j.val
      · exact congrFun he (.inl ⟨j,hs j h⟩)
      · exact D.nonsingular hf h
    have h₁ (j : Fin m) : coord j.val true f.val = 0 := by
      by_cases h : D.Double j.val
      · exact congrFun he (.inr ⟨j,ht j h⟩)
      · exact D.simple hf h (h₀ j)
    have z₀ := Cycle.separate (fun x => f.val (false,x)) h₀
    have z₁ := Cycle.separate (fun x => f.val (true,x)) h₁
    apply Subtype.ext
    funext ⟨b,x⟩
    cases b
    · exact congrFun z₀ x
    · exact congrFun z₁ x
  have h := LinearMap.finrank_le_finrank_of_injective hi
  rw [finrank_pi,Fintype.card_sum,Fintype.card_coe,Fintype.card_coe] at h
  exact h

theorem upper_simple (s : Finset (Fin m)) (hs : ∀ j : Fin m, D.Sing j.val → j ∈ s)
    (h : ∀ k, ¬D.Double k) : nullity (D.angular ℂ) ≤ s.card := by
  simpa using D.upper s ∅ hs (fun j hj => (h _ hj).elim)

end Hepta.Diagram

