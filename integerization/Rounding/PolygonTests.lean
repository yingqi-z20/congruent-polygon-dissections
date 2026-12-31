module

public import Rounding.PolygonTestsHull

@[expose] public section

/-! A closed polygonal input admits a finite affine test, valid even on
edges and vertices. Values specified by finitely many polygonal membership
tests, in particular functions constant on a finite polygonal cover, do too. -/

noncomputable section
namespace Rounding
open Set
open scoped Classical

variable {I α : Type*} {D : Set ℂ} {f : ℂ → α}

/-- Collect the affine comparisons for a finite family of predicates.
The final output may be any function of the resulting membership pattern. -/
theorem Piecewise.of_tests [Finite I] (p : I → ℂ → Prop) (hp : ∀ i, Piecewise D (p i))
    (hf : ∀ x ∈ D, ∀ y ∈ D, (∀ i, p i x ↔ p i y) → f x = f y) :
    Piecewise D f := by
  let _ := Fintype.ofFinite I
  unfold Piecewise at hp
  choose s hs using hp
  refine ⟨Finset.univ.biUnion s, ?_⟩
  intro x hx y hy he
  exact hf x hx y hy fun i => Iff.of_eq (hs i x hx y hy
    (fun l hl => he l (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hl⟩)))

/-- Closed membership, with no generic-position assumption and no need
to supply supporting lines or a cyclic order on the vertices. -/
theorem Tiling.Polygons.piecewise {U : Set ℂ} (h : Tiling.Polygons U) :
    Piecewise univ (fun x => x ∈ U) := by
  obtain ⟨K, hK, hc, rfl⟩ := h
  let _ := hK.fintype
  refine Piecewise.of_tests (fun C : K => fun x => x ∈ C.val) ?_ ?_
  · intro C
    obtain ⟨V, hv, hv'⟩ := (hc C.val C.property).1
    rw [hv']
    exact Piecewise.convexHull hv
  · intro x _ y _ he
    apply propext
    exact ⟨fun ⟨C, hC, hx⟩ => ⟨C, hC, (he ⟨C,hC⟩).mp hx⟩,
      fun ⟨C, hC, hy⟩ => ⟨C, hC, (he ⟨C,hC⟩).mpr hy⟩⟩

namespace Piecewise

variable [Finite I]

/-- The cells may use arbitrary Boolean combinations of the closed sets.
Thus common boundaries and holes can be given separate values. -/
theorem of_polygon_tests (U : I → Set ℂ) (hu : ∀ i, Tiling.Polygons (U i))
    (hf : ∀ x ∈ D, ∀ y ∈ D, (∀ i, x ∈ U i ↔ y ∈ U i) → f x = f y) :
    Piecewise D f :=
  of_tests (fun i x => x ∈ U i) (fun i => (hu i).piecewise.mono (subset_univ _)) hf

/-- Constancy on each piece of a finite cover of the specified domain.
For generic points, D may have had the shared boundaries removed. -/
theorem of_polygon_cover (U : I → Set ℂ) (hu : ∀ i, Tiling.Polygons (U i))
    (hcover : D ⊆ ⋃ i, U i)
    (hc : ∀ i, ∀ x ∈ D ∩ U i, ∀ y ∈ D ∩ U i, f x = f y) :
    Piecewise D f := by
  apply of_polygon_tests U hu
  intro x hx y hy he
  obtain ⟨i, hi⟩ := mem_iUnion.mp (hcover hx)
  exact hc i x ⟨hx, hi⟩ y ⟨hy, (he i).mp hi⟩

/-- The zero extension of a polygonal step function is covered by taking
the exterior constant to be zero. The exterior may also have any other value. -/
theorem of_polygon_constants (U : I → Set ℂ) (hu : ∀ i, Tiling.Polygons (U i))
    (hc : ∀ i, ∃ a, ∀ x ∈ D ∩ U i, f x = a)
    (ho : ∃ a, ∀ x ∈ D \ ⋃ i, U i, f x = a) : Piecewise D f := by
  apply of_polygon_tests U hu
  intro x hx y hy he
  by_cases h : x ∈ ⋃ i, U i
  · obtain ⟨i, hi⟩ := mem_iUnion.mp h
    obtain ⟨_, ha⟩ := hc i
    exact (ha x ⟨hx, hi⟩).trans (ha y ⟨hy, (he i).mp hi⟩).symm
  · have hy' : y ∉ ⋃ i, U i := by
      intro h'
      obtain ⟨i, hi⟩ := mem_iUnion.mp h'
      exact h (mem_iUnion.mpr ⟨i, (he i).mpr hi⟩)
    obtain ⟨_, ha⟩ := ho
    exact (ha x ⟨hx, h⟩).trans (ha y ⟨hy, hy'⟩).symm

end Piecewise
end Rounding
