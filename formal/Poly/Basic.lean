module

public import Mathlib.Topology.Baire.CompleteMetrizable
public import Hepta.Layout

@[expose] public section

/-! Congruent dissections in the complex plane. A region is a finite union of
closed convex hulls of finite sets with nonempty interior. -/

noncomputable section
namespace Poly
open Set Hepta

/-- An exact cover, allowing common boundaries. -/
structure Tiling {ι : Type*} (T : Set ℂ) (A : ι → Set ℂ) : Prop where
  cover : (⋃ i, A i) = T
  apart : Pairwise fun i j => Disjoint (interior (A i)) (interior (A j))

/-- All components of a piece move by the same isometry. -/
structure Dissection (n k : ℕ) where
  P : Set ℂ
  f : Fin k → Iso
  shape : Region P
  thick : (interior P).Nonempty
  cover : (⋃ i, f i '' P) = frame n 1
  apart : Pairwise fun i j => Disjoint (interior (f i '' P)) (interior (f j '' P))

def Splits (n k : ℕ) : Prop := Nonempty (Dissection n k)

namespace Dissection
variable {n k : ℕ} (D : Dissection n k)

def part (i : Fin k) := D.f i '' D.P
def rel (i j : Fin k) : Iso := (D.f i).symm.trans (D.f j)

theorem tiling : Tiling (frame n 1) D.part := ⟨D.cover,D.apart⟩
theorem region (i) : Region (D.part i) := D.shape.image _
theorem sub (i) : D.part i ⊆ frame n 1 := D.cover ▸ subset_iUnion (fun j => D.part j) i

theorem covered {w} (hw : w ∈ frame n 1) : ∃ i, w ∈ D.part i := by
  rw [← D.cover] at hw
  exact mem_iUnion.mp hw

theorem rel_part (i j) : D.rel i j '' D.part i = D.part j := by
  simp [rel, part, image_image]

theorem part_thick (i) : (interior (D.part i)).Nonempty := by
  rw [part, ← iso_int]
  exact D.thick.image _

end Dissection
end Poly
