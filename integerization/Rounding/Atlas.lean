module

public import Rounding.Link
public import Rounding.CoverBasic

@[expose] public section
/-! Uniform bounded geometry on one component. Chart origins may be changed
between operations. Only the temporary colours need a common distance. -/
noncomputable section
namespace Rounding
open scoped Classical

variable {V E : Type}

structure Atlas (G : Graph V E) (d B : ℕ) where
  ρ : V → V → ℕ
  π : V → V → Grid d
  geom : Cover.Geometry ρ π B
  hop : ∀ e, ρ (G.src e) (G.dst e) ≤ 1
  onto : ∀ c, Function.Surjective (π c)
  short : ∀ c x y, π c y ∈ box (π c x) 1 → G.Link x y B
  fiber : V → Grid d → Finset V
  mem_fiber : ∀ c z x, x ∈ fiber c z ↔ π c x = z
  fiber_card : ∀ c z, (fiber c z).card ≤ B
  star : V → Finset E
  mem_star : ∀ x e, e ∈ star x ↔ G.src e = x ∨ G.dst e = x
  degree : ∀ x, (star x).card ≤ B

namespace Atlas
variable {G : Graph V E} {B d : ℕ} (A : Atlas G d B)

def verts (c : V) (m : ℕ) : Finset V :=
  (box (0 : Grid d) m).biUnion (A.fiber c)

def edges (c : V) (m : ℕ) : Finset E :=
  ((A.verts c m).biUnion A.star).filter fun e => A.π c (G.src e) ∈ box 0 m

@[simp] theorem mem_verts (c : V) (m : ℕ) (x : V) :
    x ∈ A.verts c m ↔ A.π c x ∈ box 0 m := by
  simp only [verts, Finset.mem_biUnion, mem_fiber]
  exact ⟨fun ⟨z,hz,he⟩ => he.symm ▸ hz, fun h => ⟨_,h,rfl⟩⟩

@[simp] theorem mem_edges (c : V) (m : ℕ) (e : E) :
    e ∈ A.edges c m ↔ A.π c (G.src e) ∈ box 0 m := by
  refine ⟨fun h => (Finset.mem_filter.mp h).2, fun h => Finset.mem_filter.mpr ⟨?_,h⟩⟩
  exact Finset.mem_biUnion.mpr ⟨G.src e, (A.mem_verts ..).mpr h, (A.mem_star ..).mpr (.inl rfl)⟩

theorem span (c : V) (e : E) : A.π c (G.dst e) ∈ box (A.π c (G.src e)) B := by
  apply mem_box.mpr
  intro i
  refine (mem_box.mp (A.geom.upper c _ _) i).trans ?_
  exact_mod_cast (Nat.mul_le_mul_left B (A.hop e)).trans_eq (Nat.mul_one _)
end Atlas
end Rounding
