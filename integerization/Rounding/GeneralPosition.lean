module

public import Rounding.WallNull

/-! Keeping track of the actual exceptional sets, not just their measure.
The zero set of a nonzero real affine function on the plane is either
empty or a line. Isolated points may also be excluded using these tests. -/
@[expose] public section
noncomputable section
namespace Rounding
open MeasureTheory Set
open scoped Classical

/-- The complement is contained in countably many affine lines. -/
def OffLines (D : Set ℂ) : Prop :=
  ∃ I : Type, Countable I ∧ ∃ l : I → (ℂ →ᵃ[ℝ] ℝ),
    ∀ x, (∀ i, l i ≠ 0 → l i x ≠ 0) → x ∈ D

namespace OffLines
variable {D U : Set ℂ} {I : Type} [Countable I]

theorem ae (h : OffLines D) : ∀ᵐ x ∂volume, x ∈ D := by
  obtain ⟨J,hJ,l,hl⟩ := h
  exact (ae_walls l).mono hl

theorem dense (h : OffLines D) : Dense D := Measure.dense_of_ae h.ae

theorem mono (h : OffLines D) (hs : D ⊆ U) : OffLines U := by
  obtain ⟨J,hJ,l,hl⟩ := h
  exact ⟨J,hJ,l,fun x hx => hs (hl x hx)⟩

theorem inter (h : OffLines D) (h' : OffLines U) : OffLines (D ∩ U) := by
  obtain ⟨J,hJ,l,hl⟩ := h
  obtain ⟨K,hK,m,hm⟩ := h'
  exact ⟨J ⊕ K,inferInstance,Sum.elim l m,fun x hx =>
    ⟨hl x (fun j => hx (.inl j)),hm x (fun k => hx (.inr k))⟩⟩

theorem all {p : I → ℂ → Prop} (h : ∀ i, OffLines {x | p i x}) :
    OffLines {x | ∀ i, p i x} := by
  unfold OffLines at h
  choose J hJ l hl using h
  exact ⟨Σ i, J i,inferInstance,fun j => l j.1 j.2,fun x hx i =>
    hl i x (fun j => hx ⟨i,j⟩)⟩

theorem pull (h : OffLines D) (e : ℂ ≃ᵃ[ℝ] ℂ) : OffLines {x | e x ∈ D} := by
  obtain ⟨J,hJ,l,hl⟩ := h
  refine ⟨J,hJ,fun j => (l j).comp e.toAffineMap,fun x hx => hl _ (fun j hj => hx j ?_)⟩
  intro he
  apply hj
  apply AffineMap.ext
  intro y
  obtain ⟨z,rfl⟩ := e.surjective y
  exact DFunLike.congr_fun he z

theorem translate (h : OffLines D) (a : ℂ) : OffLines {x | x + a ∈ D} :=
  h.pull (AffineEquiv.vaddConst ℝ a)

theorem avoid (l : I → (ℂ →ᵃ[ℝ] ℝ)) : OffLines {x | ∀ i, l i ≠ 0 → l i x ≠ 0} :=
  ⟨I,inferInstance,l,fun _ h => h⟩

/-- A complex affine equation imposes at least one real affine condition
unless it is identically zero. -/
theorem avoid_complex (l : I → (ℂ →ᵃ[ℝ] ℂ)) :
    OffLines {x | ∀ i, l i ≠ 0 → l i x ≠ 0} := by
  let A := Complex.reLm.toAffineMap
  let B := Complex.imLm.toAffineMap
  refine ((avoid (fun i => A.comp (l i))).inter (avoid (fun i => B.comp (l i)))).mono ?_
  intro x hx i hi he
  have hr : A.comp (l i) = 0 := by
    by_contra hn
    apply hx.1 i hn
    change (l i x).re = 0
    rw [he,Complex.zero_re]
  have hm : B.comp (l i) = 0 := by
    by_contra hn
    apply hx.2 i hn
    change (l i x).im = 0
    rw [he,Complex.zero_im]
  exact hi (AffineMap.ext fun y => Complex.ext (DFunLike.congr_fun hr y) (DFunLike.congr_fun hm y))

theorem displacements (g : I → (ℂ →ᵃ[ℝ] ℂ)) (Γ : AddSubgroup ℂ) [Countable Γ] :
    OffLines {x | ∀ j, (g j).linear ≠ LinearMap.id → x - g j x ∉ Γ} := by
  let l (t : I × Γ) := AffineMap.id ℝ ℂ - g t.1 - AffineMap.const ℝ ℂ (t.2 : ℂ)
  refine (avoid_complex l).mono ?_
  intro x hx j hj h
  let v : Γ := ⟨x - g j x,h⟩
  have hn : l (j,v) ≠ 0 := by
    intro he
    have he' := congrArg (fun f : ℂ →ᵃ[ℝ] ℂ => f.linear) he
    simp only [l,AffineMap.sub_linear,AffineMap.id_linear,AffineMap.const_linear,
      sub_zero,AffineMap.zero_linear,sub_eq_zero] at he'
    exact hj he'.symm
  exact hx (j,v) hn (sub_self _)

end OffLines
end Rounding
