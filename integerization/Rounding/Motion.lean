module

public import Rounding.MotionOne

@[expose] public section

/-! A common finite palette for a finite family of affine motions.
Parallel layers are distinguished by their layer label even at fixed points.
The resulting colour is determined exactly by the layer and the truth pattern. -/

noncomputable section
namespace Rounding.Motion
open scoped Classical
variable {J T : Type} [Finite J] [Finite T] {S : Set ℂ}

/-- All motions use a common numbered family of comparisons. Only the
first point needs to lie in the bounded set. -/
theorem family (H : J → (ℂ →ᵃ[ℝ] ℂ)) (hp : ∀ j, TranslationPower (H j))
    (hb : Bornology.IsBounded S) :
    ∃ (n : ℕ) (F : Fin n → Form), ∀ j x, x ∈ S →
      (∀ i, 0 < F i x ↔ 0 < F i (H j x)) → x = H j x := by
  choose U hU hsep using fun j => (hp j).separates hb
  let A := ⋃ j, U j
  have hA : A.Finite := Set.finite_iUnion hU
  let _ : Fintype A := hA.fintype
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin A
  refine ⟨n, fun i => (e.symm i).val, ?_⟩
  intro j x hx ht
  apply hsep j x hx
  intro f hf
  have he := ht (e ⟨f, Set.mem_iUnion.mpr ⟨j,hf⟩⟩)
  simpa only [Equiv.symm_apply_apply] using he

/-- A finite index for every possible layer and truth pattern. -/
theorem numbered {n : ℕ} (F : Fin n → Form) :
    ∃ (C : ℕ) (colour : T → ℂ → Fin C), 0 < C ∧
      ∀ a b x y, colour a x = colour b y ↔ a = b ∧ (∀ i, 0 < F i x ↔ 0 < F i y) := by
  obtain ⟨m, ⟨e⟩⟩ := Finite.exists_equiv_fin (T × Set (Fin n))
  refine ⟨m+1, fun a x => (e (a, Chamber.pattern F x)).castSucc, Nat.succ_pos _, ?_⟩
  intro a b x y
  rw [(Fin.castSucc_injective m).eq_iff, e.apply_eq_iff_eq, Prod.mk.injEq, Set.ext_iff]
  exact Iff.rfl

theorem layers (H : J → (ℂ →ᵃ[ℝ] ℂ)) (hp : ∀ j, TranslationPower (H j))
    (hb : Bornology.IsBounded S) :
    ∃ (n C : ℕ) (F : Fin n → (ℂ →ᵃ[ℝ] ℝ)) (colour : T → ℂ → Fin C), 0 < C ∧
      (∀ a b x y, colour a x = colour b y ↔ a = b ∧ (∀ i, 0 < F i x ↔ 0 < F i y)) ∧
      ∀ (j : J) (a b : T) (x : ℂ), x ∈ S → H j x ∈ S →
        colour a x = colour b (H j x) → a = b ∧ x = H j x := by
  obtain ⟨n, F, hF⟩ := family H hp hb
  obtain ⟨C, colour, hC, hc⟩ := numbered (T := T) F
  refine ⟨n, C, F, colour, hC, hc, ?_⟩
  intro j a b x hx _ he
  obtain ⟨hab, ht⟩ := (hc ..).mp he
  exact ⟨hab, hF j x hx ht⟩

theorem comparisons (H : J → (ℂ →ᵃ[ℝ] ℂ)) (hp : ∀ j, TranslationPower (H j))
    (hb : Bornology.IsBounded S) :
    ∃ (n C : ℕ) (F : Fin n → (ℂ →ᵃ[ℝ] ℝ)) (colour : ℂ → Fin C), 0 < C ∧
      (∀ x y, colour x = colour y ↔ ∀ i, 0 < F i x ↔ 0 < F i y) ∧
      ∀ (j : J) (x : ℂ), x ∈ S → H j x ∈ S →
        colour x = colour (H j x) → x = H j x := by
  obtain ⟨n, C, F, colour, hC, hc, hsep⟩ := layers (T := Unit) H hp hb
  refine ⟨n, C, F, colour (), hC, ?_, ?_⟩
  · intro x y
    rw [hc]
    exact and_iff_right rfl
  · intro j x hx hy he
    exact (hsep j () () x hx hy he).2

end Rounding.Motion
