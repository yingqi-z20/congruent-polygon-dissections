module

public import Poly.TriAxisAffine

@[expose] public section

/-! The fixed-axis classification in `triangle_more/result/axes.md`.
For translations and half turns the square condition holds on every
nondegenerate triangle. With reflections in a prescribed median and its
perpendicular, twice a square is also possible. -/
noncomputable section
namespace Poly
open Hepta Set Complex TriGrid
open scoped ComplexConjugate

variable {a b c u : ℂ} {k : ℕ}

namespace TriGrid
open TriAxis

/-- Congruent copies using the designated class of rigid motions. -/
def Admits (Q : Set ℂ) (k : ℕ) (allowed : Iso → Prop) : Prop :=
  ∃ (P : Set ℂ) (f : Fin k → Iso), Region P ∧ (interior P).Nonempty ∧
    Tiling Q (fun i => f i '' P) ∧ ∀ i, allowed (f i)

theorem parallel_iff (ht : (interior (tri a b c)).Nonempty) :
    Admits (tri a b c) k Parallel ↔ ∃ h : ℕ, 0 < h ∧ k = h^2 := by
  constructor
  · rintro ⟨P,f,hp,hi,hT,hf⟩
    obtain ⟨e,_,_,_,he⟩ := chart ht
    choose p h₁ h₂ using fun i => parallel_pose (hf i) e
    exact (boardOfAffine hp hi hT he p h₁).square h₂
  · rintro ⟨h,hh,rfl⟩
    obtain ⟨f,hf,hT⟩ := tile_triangle ht hh
    have hp := shrink_cell (triangle_cell ht) hh
    exact ⟨_,f,region_cell hp,hp.thick,hT,hf⟩

theorem isosceles_axes_iff (ht : (interior (tri a b c)).Nonempty)
    (g : Iso) (hg : ∀ z, g z = u^2 * conj z + g 0)
    (ha : g a = a) (hb : g b = c) (hc : g c = b) :
    Admits (tri a b c) k (Axes u) ↔ ∃ h : ℕ, 0 < h ∧ (k = h^2 ∨ k = 2*h^2) := by
  constructor
  · rintro ⟨P,f,hp,hi,hT,hf⟩
    obtain ⟨e,h₁,h₂,h₃,he⟩ := chart ht
    have hs := chart_symmetry ht ha hb hc h₁ h₂ h₃
    choose p h using fun i => axes_pose (hf i) hg hs
    exact (boardOfAffine hp hi hT he p h).classify
  · rintro ⟨h,hh,rfl|rfl⟩
    · obtain ⟨P,f,hp,hi,hT,hf⟩ := (parallel_iff ht).mpr ⟨h,hh,rfl⟩
      exact ⟨P,f,hp,hi,hT,fun i => Or.inl (hf i)⟩
    · obtain ⟨hp,f,hf,hT⟩ := tile_isosceles ht g hg ha hb hc hh
      exact ⟨_,f,region_cell hp,hp.thick,hT,hf⟩

end TriGrid

theorem triangle_axes_necessary (hu : u ∈ crown 3 1)
    (D : Dissection 3 k) (hf : ∀ i, Axes u (D.f i)) :
    ∃ h : ℕ, 0 < h ∧ (k = h^2 ∨ k = 2*h^2) := by
  have ht := frame_interior (n := 3) le_rfl
  have hT := D.tiling
  rw [frame_three hu] at ht hT
  obtain ⟨g,hg,ha,hb,hc⟩ := median_symmetry hu
  exact (isosceles_axes_iff ht g hg ha hb hc).mp ⟨D.P,D.f,D.shape,D.thick,hT,hf⟩

/-- For any fixed median of the equilateral triangle, translations, half
turns and the two prescribed reflection directions give precisely these
numbers of pieces. No connectedness assumption is needed. -/
theorem triangle_axes_iff (hu : u ∈ crown 3 1) :
    (∃ D : Dissection 3 k, ∀ i, Axes u (D.f i)) ↔
      ∃ h : ℕ, 0 < h ∧ (k = h^2 ∨ k = 2*h^2) :=
  ⟨fun ⟨D,hD⟩ => triangle_axes_necessary hu D hD,triangle_axes_sufficient hu⟩

theorem triangle_parallel_necessary (D : Dissection 3 k) (hf : ∀ i, Parallel (D.f i)) :
    ∃ h : ℕ, 0 < h ∧ k = h^2 := by
  have ht := frame_interior (n := 3) le_rfl
  have hT := D.tiling
  rw [frame_three (show (1:ℂ) ∈ crown 3 1 from rfl)] at ht hT
  exact (parallel_iff ht).mp ⟨D.P,D.f,D.shape,D.thick,hT,hf⟩

theorem triangle_parallel_iff :
    (∃ D : Dissection 3 k, ∀ i, Parallel (D.f i)) ↔ ∃ h : ℕ, 0 < h ∧ k = h^2 := by
  refine ⟨fun ⟨D,hD⟩ => triangle_parallel_necessary D hD,?_⟩
  rintro ⟨h,hh,rfl⟩
  obtain ⟨D,_,hD⟩ := triangle_square_parallel hh
  exact ⟨D,hD⟩

end Poly
