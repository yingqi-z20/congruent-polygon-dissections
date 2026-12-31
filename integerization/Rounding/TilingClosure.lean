module

public import Rounding.ChamberCells

@[expose] public section

/-! From unique coverage at generic points to a tiling by closed polygonal
sets. Finiteness enters only in commuting a union with closure. -/

noncomputable section
namespace Rounding.Tiling
open Set
variable {ι : Type} {D P Q : Set ℂ} {e : ι → ℂ ≃ᵢ ℂ}

def Polygons (Q : Set ℂ) : Prop :=
  ∃ K : Set (Set ℂ), K.Finite ∧
    (∀ C ∈ K, (∃ V : Set ℂ, V.Finite ∧ C = convexHull ℝ V) ∧ (interior C).Nonempty) ∧
    Q = ⋃₀ K

/-- The conclusion of `Chamber.polygons` and `Chamber.selection`. -/
def Cells (D Q : Set ℂ) : Prop :=
  Polygons (closure Q) ∧ closure Q ∩ D = Q ∧ (Q.Nonempty → (interior (closure Q)).Nonempty)

structure Generic (D P Q : Set ℂ) (e : ι → ℂ ≃ᵢ ℂ) : Prop where
  invariant : ∀ i x, e i x ∈ D ↔ x ∈ D
  legal : ∀ i, e i '' Q ⊆ P
  exact_one : ∀ x ∈ P ∩ D, ∃! i, x ∈ e i '' Q

structure Tiles (P C : Set ℂ) (e : ι → ℂ ≃ᵢ ℂ) : Prop where
  polygons : Polygons C
  cover : (⋃ i, e i '' C) = P
  disjoint : Pairwise fun i j => Disjoint (interior (e i '' C)) (interior (e j '' C))
  solid : (interior P).Nonempty → (interior C).Nonempty

namespace Polygons

theorem compact (h : Polygons P) : IsCompact P := by
  obtain ⟨K, hK, hc, rfl⟩ := h
  apply hK.isCompact_sUnion
  intro C hC
  obtain ⟨V, hV, rfl⟩ := (hc C hC).1
  exact hV.isCompact_convexHull ℝ

theorem regular (h : Polygons P) : closure (interior P) = P := by
  refine Set.Subset.antisymm (closure_minimal interior_subset h.compact.isClosed) ?_
  obtain ⟨K, _, hc, rfl⟩ := h
  rintro x ⟨C, hC, hx⟩
  have hs : C ⊆ ⋃₀ K := fun _ hy => ⟨C, hC, hy⟩
  have hv : Convex ℝ C := by
    obtain ⟨V, _, rfl⟩ := (hc C hC).1
    exact convex_convexHull _ _
  apply closure_mono (interior_mono hs)
  rw [hv.closure_interior_eq_closure_of_nonempty_interior (hc C hC).2]
  exact subset_closure hx

/-- Every dense generic domain recovers a full-dimensional polygonal
layer after closure, including its boundary. -/
theorem closure_inter (h : Polygons P) (hd : Dense D) : closure (P ∩ D) = P := by
  refine Set.Subset.antisymm (closure_minimal inter_subset_left h.compact.isClosed) ?_
  have hs : interior P ∩ D ⊆ P ∩ D := inter_subset_inter_left _ interior_subset
  have hi : interior P ⊆ closure (P ∩ D) := fun x hx =>
    closure_mono hs (isOpen_interior.inter_closure ⟨hx, hd x⟩)
  exact h.regular.symm.subset.trans (closure_minimal hi isClosed_closure)

end Polygons

namespace Generic

/-- Taking the closure introduces no new generic point in any copy. -/
theorem agree (h : Generic D P Q e) (hq : closure Q ∩ D = Q) (i : ι) :
    (e i '' closure Q) ∩ D = e i '' Q := by
  apply Set.Subset.antisymm
  · rintro _ ⟨⟨x, hx, rfl⟩, hd⟩
    exact ⟨x, hq ▸ (show x ∈ closure Q ∩ D from ⟨hx, (h.invariant i x).mp hd⟩), rfl⟩
  · rintro _ ⟨x, hx, rfl⟩
    have hx' : x ∈ closure Q ∩ D := hq.symm ▸ hx
    exact ⟨⟨x, hx'.1, rfl⟩, (h.invariant i x).mpr hx'.2⟩

theorem union_eq (h : Generic D P Q e) (hq : Q ⊆ D) : (⋃ i, e i '' Q) = P ∩ D := by
  apply Set.Subset.antisymm
  · intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    refine ⟨h.legal i hi, ?_⟩
    obtain ⟨y, hy, rfl⟩ := hi
    exact (h.invariant i y).mpr (hq hy)
  · exact fun x hx => mem_iUnion.mpr (h.exact_one x hx).exists

theorem cover [Finite ι] (h : Generic D P Q e) (hp : closure (P ∩ D) = P)
    (hq : Q ⊆ D) : (⋃ i, e i '' closure Q) = P := by
  calc
    _ = ⋃ i, closure (e i '' Q) := iUnion_congr fun i => (e i).toHomeomorph.image_closure Q
    _ = closure (⋃ i, e i '' Q) := (closure_iUnion_of_finite _).symm
    _ = P := (congrArg closure (h.union_eq hq)).trans hp

theorem disjoint (h : Generic D P Q e) (hd : Dense D) (hq : closure Q ∩ D = Q) :
    Pairwise fun i j => Disjoint (interior (e i '' closure Q)) (interior (e j '' closure Q)) := by
  intro i j hij
  apply Set.disjoint_left.mpr
  intro w hi hj
  have ho : IsOpen (interior (e i '' closure Q) ∩ interior (e j '' closure Q)) :=
    isOpen_interior.inter isOpen_interior
  obtain ⟨x, hx, hxi, hxj⟩ := hd.exists_mem_open ho ⟨w, hi, hj⟩
  have hi' : x ∈ e i '' Q := by rw [← h.agree hq i]; exact ⟨interior_subset hxi, hx⟩
  have hj' : x ∈ e j '' Q := by rw [← h.agree hq j]; exact ⟨interior_subset hxj, hx⟩
  exact hij ((h.exact_one x ⟨h.legal i hi', hx⟩).unique hi' hj')

theorem close [Finite ι] (h : Generic D P Q e) (hd : Dense D)
    (hp : closure (P ∩ D) = P) (hq : Cells D Q) : Tiles P (closure Q) e := by
  obtain ⟨hpoly, hagree, hsolid⟩ := hq
  have hQD : Q ⊆ D := by rw [← hagree]; exact inter_subset_right
  refine ⟨hpoly, h.cover hp hQD, h.disjoint hd hagree, ?_⟩
  intro hi
  obtain ⟨x, hx, hx'⟩ := hd.exists_mem_open isOpen_interior hi
  obtain ⟨_, ⟨y, hy, _⟩, _⟩ := h.exact_one x ⟨interior_subset hx', hx⟩
  exact hsolid ⟨y, hy⟩

end Generic
end Rounding.Tiling
