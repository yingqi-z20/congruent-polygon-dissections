module

public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Hepta.Transfer
public import Poly.Basic
public import Mathlib.Analysis.Normed.Affine.AddTorsorBases

@[expose] public section

/-! Equivalence with the Euclidean coordinates, lists of vertices, and
literal polygon predicate used in the existing five-piece project. -/
noncomputable section
namespace Poly
open Set Hepta
variable {n k : ℕ}

/-- A full-dimensional cell has at least three *distinct* generating points. -/
theorem three_points {V : Set Plane} (hf : V.Finite)
    (ht : (interior (convexHull ℝ V)).Nonempty) : 3 ≤ hf.toFinset.toList.length := by
  let : Fintype V := hf.fintype
  have hv : V.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty] at h
    simp [h] at ht
  let : Nonempty V := hv.to_subtype
  rw [Finset.length_toList,hf.card_toFinset]
  have h := finrank_vectorSpan_range_add_one_le ℝ (Subtype.val : V → Plane)
  have he : range (Subtype.val : V → Plane) = V := by ext; simp
  rw [he,← direction_affineSpan,affineSpan_eq_top_of_nonempty_interior ht] at h
  rw [AffineSubspace.direction_top,finrank_top,finrank_euclideanSpace,Fintype.card_fin] at h
  exact h

/-- No extra vertices are needed to convert a finite generating set to a list. -/
theorem cell_to_list {C : Set ℂ} (h : Cell C) :
    ∃ l : List Plane, 3 ≤ l.length ∧ coords.symm '' C = convexHull ℝ {x | x ∈ l} := by
  obtain ⟨⟨V,hf,rfl⟩,ht⟩ := h
  have hi : (interior (convexHull ℝ (coords.symm '' V))).Nonempty := by
    rw [← iso_hull,← iso_int]
    exact ht.image _
  have hV := hf.image coords.symm
  exact ⟨_,three_points hV hi,by simp only [iso_hull,Finset.mem_toList,hV.mem_toFinset,ofPred_mem_eq]⟩

theorem region_to_polygonal {Q : Set ℂ} (hr : Region Q) (ht : (interior Q).Nonempty) :
    Polygonal (coords.symm '' Q) := by
  obtain ⟨K,hf,hK,rfl⟩ := hr
  choose! l hl he using fun C hC => cell_to_list (hK C hC)
  have hm (L) : L ∈ hf.toFinset.toList.map l ↔ ∃ C ∈ K, l C = L := by
    simp only [List.mem_map, Finset.mem_toList,hf.mem_toFinset]
  obtain ⟨p,hp⟩ := ht
  obtain ⟨C,hc,_⟩ := mem_sUnion.mp (interior_subset hp)
  refine ⟨hf.toFinset.toList.map l,List.ne_nil_of_mem ((hm _).mpr ⟨C,hc,rfl⟩),?_,?_⟩
  · intro L hL
    obtain ⟨D,hd,rfl⟩ := (hm L).mp hL
    refine ⟨hl D hd,(List.finite_toSet _).isClosed_convexHull _,?_⟩
    rw [← he D hd, ← iso_int]
    exact (hK D hd).thick.image _
  · ext x
    rw [mem_iUnion₂]
    constructor
    · rintro ⟨w,hw,rfl⟩
      obtain ⟨D,hd,hw'⟩ := mem_sUnion.mp hw
      refine ⟨l D, (hm _).mpr ⟨D,hd,rfl⟩, ?_⟩
      rw [← he D hd]
      exact mem_image_of_mem _ hw'
    · rintro ⟨L,hL,hx⟩
      obtain ⟨D,hd,rfl⟩ := (hm L).mp hL
      rw [← he D hd] at hx
      exact image_mono (subset_sUnion_of_mem hd) hx

/-- Exactly the polygon and finite lists of nondegenerate closed polygons
from Hepta.Basic, with the index set generalized from five to k. -/
def Cuts (n : ℕ) (P : Set Plane) (f : Fin k → (Plane ≃ᵢ Plane)) : Prop :=
  Polygonal P ∧ (⋃ i, f i '' P) = polygon n ∧
    Pairwise fun i j => Disjoint (interior (f i '' P)) (interior (f j '' P))

def Admits (n k : ℕ) : Prop :=
  ∃ (P : Set Plane) (f : Fin k → (Plane ≃ᵢ Plane)), Cuts n P f

def Retains (n k : ℕ) : Prop :=
  ∃ (P : Set Plane) (f : Fin k → (Plane ≃ᵢ Plane)),
    Cuts n P f ∧ Metric.diam P = Metric.diam (polygon n)

def toPlane (g : Iso) : Plane ≃ᵢ Plane := (coords.trans g).trans coords.symm
def toComplex (f : Plane ≃ᵢ Plane) : Iso := (coords.symm.trans f).trans coords

theorem Dissection.cuts (D : Dissection n k) (hn : 0 < n) :
    Cuts n (coords.symm '' D.P) (fun i => toPlane (D.f i)) := by
  have he (i) : toPlane (D.f i) '' (coords.symm '' D.P) = coords.symm '' D.part i := by
    simp [toPlane,Dissection.part,image_image]
  refine ⟨region_to_polygonal D.shape D.thick,?_,?_⟩
  · simp_rw [he]
    rw [← image_iUnion,D.tiling.cover,← coords_polygon hn]
    exact coords.toEquiv.symm_image_image _
  · intro i j h
    rw [he,he,← iso_int,← iso_int,disjoint_image_iff coords.symm.injective]
    exact D.apart h

def Cuts.dissection {P : Set Plane} {f : Fin k → (Plane ≃ᵢ Plane)}
    (h : Cuts n P f) (hn : 0 < n) : Dissection n k :=
  let g := fun i => toComplex (f i)
  have he (i) : g i '' (coords '' P) = coords '' (f i '' P) := by
    simp [g,toComplex,image_image]
  { P := coords '' P
    f := g
    shape := h.1.transfer.1
    thick := h.1.transfer.2
    cover := by
      simp_rw [he]
      rw [← image_iUnion,h.2.1,coords_polygon hn]
    apart := by
      intro i j hij
      rw [he,he,← iso_int coords,← iso_int coords,disjoint_image_iff coords.injective]
      exact h.2.2 hij }

theorem splits_iff_admits (hn : 0 < n) : Splits n k ↔ Admits n k := by
  constructor
  · rintro ⟨D⟩
    exact ⟨_,_,D.cuts hn⟩
  · rintro ⟨P,f,h⟩
    exact ⟨h.dissection hn⟩

theorem splits_five_iff (hn : 0 < n) : Splits n 5 ↔ Hepta.Five n :=
  splits_iff_admits hn

theorem retains_iff (hn : 0 < n) :
    Retains n k ↔ ∃ D : Dissection n k, Metric.diam D.P = Metric.diam (frame n 1) := by
  constructor
  · rintro ⟨P,f,h,hd⟩
    refine ⟨h.dissection hn,?_⟩
    change Metric.diam (coords '' P) = _
    rw [← coords_polygon hn,coords.diam_image,coords.diam_image,hd]
  · rintro ⟨D,hd⟩
    refine ⟨_,_,D.cuts hn,?_⟩
    rw [coords.symm.diam_image,hd,← coords_polygon hn,coords.diam_image]

end Poly
