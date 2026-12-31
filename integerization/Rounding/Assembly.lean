module

public import Rounding.TilingClosure

/-! Assemble two families of placements of a common piece and normalize
the resulting parent polygon. The two index sets stay disjoint. -/
@[expose] public section
noncomputable section
namespace Rounding.Tiling
open Set
variable {ι κ : Type} {A A' Q : Set ℂ} {f : ι → ℂ ≃ᵢ ℂ} {g : κ → ℂ ≃ᵢ ℂ}

theorem Polygons.solid (h : Polygons Q) (hne : Q.Nonempty) : (interior Q).Nonempty := by
  obtain ⟨K,_,hc,rfl⟩ := h
  obtain ⟨x,hx⟩ := hne
  obtain ⟨C,hC,_⟩ := mem_sUnion.mp hx
  exact (hc C hC).2.mono (interior_mono (subset_sUnion_of_mem hC))

theorem Tiles.sub (h : Tiles A Q f) (i : ι) : f i '' Q ⊆ A :=
  h.cover ▸ subset_iUnion (fun i => f i '' Q) i

theorem Tiles.move (h : Tiles A Q f) (u : ℂ ≃ᵢ ℂ) :
    Tiles (u '' A) Q (fun i => (f i).trans u) := by
  have im (i : ι) : ⇑((f i).trans u) '' Q = u '' (f i '' Q) := by rw [image_image]; rfl
  have int (U : Set ℂ) : u '' interior U = interior (u '' U) := u.toHomeomorph.image_interior U
  refine ⟨h.polygons,?_,?_,?_⟩
  · simp_rw [im,← image_iUnion,h.cover]
  · intro i j hij
    rw [im,im,← int,← int]
    exact disjoint_image_of_injective u.injective (h.disjoint hij)
  · intro ha
    rw [← int] at ha
    exact h.solid (image_nonempty.mp ha)

theorem Tiles.join (h : Tiles A Q f) (h' : Tiles A' Q g)
    (hd : Disjoint (interior A) (interior A')) :
    Tiles (A ∪ A') Q (Sum.elim f g) := by
  have hm (i : ι) (j : κ) : Disjoint (interior (f i '' Q)) (interior (g j '' Q)) :=
    hd.mono (interior_mono (h.sub i)) (interior_mono (h'.sub j))
  refine ⟨h.polygons,?_,?_,?_⟩
  · rw [iUnion_sum]
    exact congrArg₂ (· ∪ ·) h.cover h'.cover
  · rintro (i|i) (j|j) hij
    · exact h.disjoint (fun he => hij (congrArg Sum.inl he))
    · exact hm i j
    · exact (hm j i).symm
    · exact h'.disjoint (fun he => hij (congrArg Sum.inr he))
  · intro ha
    apply h.polygons.solid
    obtain ⟨x,hx⟩ := ha.mono interior_subset
    rcases hx with hx|hx
    · rw [← h.cover] at hx
      obtain ⟨i,hi⟩ := mem_iUnion.mp hx
      exact image_nonempty.mp ⟨_,hi⟩
    · rw [← h'.cover] at hx
      obtain ⟨i,hi⟩ := mem_iUnion.mp hx
      exact image_nonempty.mp ⟨_,hi⟩

theorem Tiles.reindex (h : Tiles A Q f) (u : κ ≃ ι) : Tiles A Q (f ∘ u) :=
  ⟨h.polygons,(u.surjective.iUnion_comp _).trans h.cover,
    fun _ _ hij => h.disjoint (u.injective.ne hij),h.solid⟩

end Rounding.Tiling
