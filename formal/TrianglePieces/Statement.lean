module

public import TrianglePieces.One
public import Poly.Euclidean

@[expose] public section

/-! The public predicate uses the same Euclidean polygon and simultaneous
isometries as Poly.Cuts. The passage to complex coordinates is reversible. -/
noncomputable section
namespace Poly.Pieces
open Set Hepta
open scoped Classical

variable {n k t : ℕ}

section
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Exactly t nondegenerate closed triangles with disjoint interiors.
The order of their vertices can be chosen independently. -/
def Triangulates (P : Set E) (t : ℕ) : Prop :=
  ∃ a b c : Fin t → E,
    (∀ j, (interior (convexHull ℝ ({a j,b j,c j} : Set E))).Nonempty) ∧
    (⋃ j, convexHull ℝ ({a j,b j,c j} : Set E)) = P ∧
    Pairwise fun i j => Disjoint (interior (convexHull ℝ ({a i,b i,c i} : Set E)))
      (interior (convexHull ℝ ({a j,b j,c j} : Set E)))

theorem Triangulates.image {P : Set E} (h : Triangulates P t) (f : E ≃ᵢ F) :
    Triangulates (f '' P) t := by
  obtain ⟨a,b,c,ht,hc,hd⟩ := h
  have he (i) : convexHull ℝ ({f (a i),f (b i),f (c i)} : Set F) =
      f '' (convexHull ℝ ({a i,b i,c i} : Set E)) := by
    rw [iso_hull,image_insert_eq,image_insert_eq,image_singleton]
  refine ⟨fun i => f (a i),fun i => f (b i),fun i => f (c i),?_,?_,?_⟩
  · intro j
    rw [he,← iso_int]
    exact (ht j).image _
  · simp_rw [he]
    rw [← image_iUnion,hc]
  · intro i j hne
    rw [he,he,← iso_int,← iso_int,disjoint_image_iff f.injective]
    exact hd hne

end

/-- k congruent copies of a prototype triangulated into exactly t triangles. -/
def HasTriangleCount (n k t : ℕ) : Prop :=
  ∃ (P : Set Plane) (f : Fin k → (Plane ≃ᵢ Plane)), Cuts n P f ∧ Triangulates P t

theorem hasTriangleCount_iff (hn : 0 < n) :
    HasTriangleCount n k t ↔ Nonempty (Diagram n k t) := by
  constructor
  · rintro ⟨P,f,h,hT⟩
    obtain ⟨a,b,c,ht,hc,hd⟩ := hT.image coords
    exact ⟨⟨h.dissection hn,fun i => ⟨a i,b i,c i,ht i⟩,⟨hc,hd⟩⟩⟩
  · rintro ⟨A⟩
    have ht : Triangulates A.D.P t :=
      ⟨fun j => (A.T j).a,fun j => (A.T j).b,fun j => (A.T j).c,
        fun j => (A.T j).thick,A.tile.cover,A.tile.apart⟩
    exact ⟨_,_,A.D.cuts hn,ht.image coords.symm⟩

/-- The three lower bounds apply without any restriction on the seams,
connectedness, or orientation of the copies. -/
theorem triangle_bounds (hn : 3 ≤ n) (h : HasTriangleCount n k t) :
    n-2 ≤ k*t ∧ (3 ≤ k → n ≤ k*t) ∧ (¬ k ∣ 2*n → n-3 ≤ (k-1)*t) := by
  obtain ⟨A⟩ := (hasTriangleCount_iff (by omega)).mp h
  exact ⟨A.lower hn,A.sharp_lower hn,A.stronger hn⟩

end Poly.Pieces
