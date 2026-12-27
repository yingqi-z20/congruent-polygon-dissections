/- Adapted from dtq1997/polygon-dissection, RegThree/Transfer.lean
   revision cca097a75c1275f8a2d561c9a6cfe4070d8b05ca, Apache-2.0.
   Modified for Hepta. See ../NOTICE and ../LICENSE. -/
module

public import Hepta.Layout
public import Hepta.Intercept

@[expose] public section

noncomputable section
/-! Conjugate the literal problem to the complex plane. -/
namespace Hepta
open Set Complex

open scoped ComplexConjugate

/-- Coordinates in the real orthonormal basis (1, i). -/
def coords : Plane ≃ᵢ ℂ := Complex.orthonormalBasisOneI.repr.symm.toIsometryEquiv

variable {n : ℕ} {P : Set Plane}

theorem coords_vertex (i : Fin n) : coords (vertex n i) = root n ^ i.val := by
  rw [root_pow,cis,step,show (i.val:ℝ)*(2*Real.pi/n) = 2*Real.pi*i.val/n by ring]
  change Complex.orthonormalBasisOneI.repr.symm _ = _
  rw [Complex.orthonormalBasisOneI_repr_symm_apply,exp_mul_I,← ofReal_cos,← ofReal_sin]
  rfl

theorem coords_polygon (hn : 0 < n) : coords '' polygon n = frame n 1 := by
  let : NeZero n := ⟨hn.ne'⟩
  rw [polygon,iso_hull,frame]; congr 1
  ext z
  constructor
  · rintro ⟨_,⟨i,rfl⟩,rfl⟩
    rw [coords_vertex]; exact (root_pow_n hn i.val).trans (one_pow _).symm
  · intro hz
    obtain ⟨k,hk,he⟩ := (root_primitive hn).eq_pow_of_pow_eq_one (show z^n = 1 from Eq.trans hz (one_pow _))
    exact ⟨_,⟨⟨k,hk⟩,rfl⟩,(coords_vertex _).trans he⟩

theorem Polygonal.transfer (h : Polygonal P) :
    Region (coords '' P) ∧ (interior (coords '' P)).Nonempty := by
  obtain ⟨L,hL,hp,rfl⟩ := h
  let C := fun l : List Plane => convexHull ℝ {p | p ∈ l}
  have cell (l) (hl : l ∈ L) : Cell (coords '' C l) := by
    refine ⟨⟨_,(List.finite_toSet l).image coords,iso_hull coords _⟩,?_⟩
    rw [← iso_int]; exact (hp l hl).2.2.image _
  constructor
  · refine ⟨_,(List.finite_toSet L).image (fun l => coords '' C l),?_,?_⟩
    · rintro _ ⟨l,hl,rfl⟩; exact cell l hl
    · rw [sUnion_image]; simp only [image_iUnion]; rfl
  · obtain ⟨l,hl⟩ := List.exists_mem_of_ne_nil L hL
    exact (cell l hl).thick.mono (interior_mono (image_mono (subset_iUnion₂_of_subset l hl (Subset.refl _))))

theorem Five.layout (h : Five n) (hn : 0 < n) : Nonempty (Layout n) := by
  obtain ⟨P,f,hp,he,hd⟩ := h
  let g := fun i => (coords.symm.trans (f i)).trans coords
  have hg (i) : g i '' (coords '' P) = coords '' (f i '' P) := by simp [g,image_image]
  exact ⟨⟨_,g,hp.transfer.1,hp.transfer.2,by simp_rw [hg]; rw [← image_iUnion,he,coords_polygon hn],
    fun i j hi => by dsimp only; rw [hg,hg,← iso_int coords,← iso_int coords,disjoint_image_iff coords.injective]; exact hd hi⟩⟩
end Hepta
