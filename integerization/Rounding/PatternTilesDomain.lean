module

public import Rounding.LayerAction
public import Rounding.Wall
public import Rounding.GeneralPosition

@[expose] public section

/-! Remove each exceptional comparison wall on every translate and
symmetry image. There are only countably many such tests. -/

noncomputable section
open MeasureTheory Set
namespace Rounding.Pattern.Symmetry

variable {Γ : AddSubgroup ℂ} {I S T : Type} {P : Pattern Γ I S T}
  {D : Set ℂ} {H : Type} [Group H] [MulAction H I] [MulAction H S] [MulAction H T]
  (sym : P.Symmetry H D)

/-- A common domain on which the comparison signs are regular. Invariance
holds for both directions of the transformations used by the two layers. -/
theorem avoid_walls [Countable H] [Countable Γ] {J : Type} [Countable J]
    (F : J → (ℂ →ᵃ[ℝ] ℝ)) (hD : ∀ᵐ x ∂volume, x ∈ D)
    (hadd : ∀ x ∈ D, ∀ a : Γ, x + (a : ℂ) ∈ D) :
    ∃ E ⊆ D, Dense E ∧ (∀ᵐ x ∂volume, x ∈ E) ∧ (OffLines D → OffLines E) ∧
      (∀ x ∈ E, ∀ j, F j ≠ 0 → F j x ≠ 0) ∧
      (∀ h x, sym.g h x ∈ E ↔ x ∈ E) ∧ (∀ a : Γ, ∀ x, x + (a : ℂ) ∈ E ↔ x ∈ E) := by
  let E := {x | x ∈ D ∧ ∀ h : H, ∀ a : Γ, ∀ j, F j ≠ 0 → F j (sym.g h x + (a : ℂ)) ≠ 0}
  have hae : ∀ᵐ x ∂volume, x ∈ E := by
    refine hD.and (ae_all_iff.mpr fun h => ae_all_iff.mpr fun a => ?_)
    have ht := (measurePreserving_add_right volume (a : ℂ)).quasiMeasurePreserving.ae (ae_walls F)
    exact (affine_quasiMeasurePreserving (sym.g h).toLinearEquiv.toAffineEquiv).ae ht
  have hlines (hd : OffLines D) : OffLines E := by
    refine hd.inter (U := {x | ∀ h : H, ∀ a : Γ, ∀ j, F j ≠ 0 → F j (sym.g h x + (a:ℂ)) ≠ 0}) ?_
    apply OffLines.all
    intro h
    apply OffLines.all
    intro a
    exact ((OffLines.avoid F).translate (a:ℂ)).pull (sym.g h).toLinearEquiv.toAffineEquiv
  have stable (h : H) {x : ℂ} (hx : x ∈ E) : sym.g h x ∈ E := by
    refine ⟨(sym.stable h x).mpr hx.1, ?_⟩
    intro g a j hj
    rw [← sym.g_mul]
    exact hx.2 (g*h) a j hj
  have translate (a : Γ) {x : ℂ} (hx : x ∈ E) : x + (a : ℂ) ∈ E := by
    refine ⟨hadd x hx.1 a, ?_⟩
    intro g b j hj
    rw [map_add (sym.g g), add_assoc]
    simpa only [AddSubgroup.coe_add, sym.coe_rot] using hx.2 g (sym.rot g a + b) j hj
  refine ⟨E, fun _ hx => hx.1, Measure.dense_of_ae hae, hae, hlines, ?_, ?_, ?_⟩
  · intro x hx j hj
    simpa using hx.2 1 0 j hj
  · intro h x
    exact ⟨fun hx => by simpa [← sym.g_mul] using stable h⁻¹ hx, stable h⟩
  · intro a x
    exact ⟨fun hx => by simpa using translate (-a) hx, translate a⟩

end Rounding.Pattern.Symmetry
