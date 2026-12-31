module

public import Rounding.LayerAction
public import Rounding.PatternStar
public import Rounding.Physical
public import Rounding.Frame

@[expose] public section
/-! Rooted charts on the actual layered components. -/
noncomputable section
namespace Rounding.Pattern.Symmetry
open scoped Classical

variable {Γ : AddSubgroup ℂ} {I S T H : Type} [Group H] [MulAction H I]
    [MulAction H S] [MulAction H T] {D : Set ℂ} {P : Pattern Γ I S T}
    {d B : ℕ} (sym : P.Symmetry H D)

structure Geometry (sym : P.Symmetry H D) (d : ℕ) where
  π : Γ →+ Grid d
  onto : Function.Surjective π
  discrete : Lattice.Discrete π
  periods : LatticeFacts (periods π)
  add : ∀ z ∈ D, ∀ a : Γ, z + (a : ℂ) ∈ D
  free : ∀ z ∈ D, ∀ h, z - sym.g h z ∈ Γ → h = 1
  physical_free : ∀ z ∈ D, ∀ u, ∀ h, sym.g h (z + sym.p u) = z + sym.p u → h = 1
  R : ℝ
  bound : ∀ u x, x ∈ P.layer u → ‖x‖ ≤ R
  cover : ∀ z ∈ D, ∃ a : Γ, π a = 0 ∧ ∃ u, z + (a : ℂ) ∈ P.layer u
  K : Γ → ℕ
  route : ∀ z ∈ D, ∀ x y : P.V z, (P.graph z).Link x y (K (y.val.2 - x.val.2))

namespace Geometry
variable {sym} (X : sym.Geometry d) {z : ℂ}

variable [Fintype H]

def axes (sym : P.Symmetry H D) (x : ℂ) (a : S ⊕ T) : H :=
  Frame.norm sym.g (x + sym.p a)

def grid (v : S ⊕ T → H) (a b : S ⊕ T) (x : Γ) : Grid d :=
  X.π (sym.rot (v a) x + sym.δ (v a) b - sym.δ (v a) a)

theorem axes_tests [Fintype S] [Fintype T] (sym : P.Symmetry H D) :
    Piecewise D (axes sym) := by
  have h (u : S ⊕ T) : Piecewise D (fun x => axes sym x u) := by
    let tr : ℂ →ᵃ[ℝ] ℂ :=
      { toFun := fun x => x + sym.p u
        linear := LinearMap.id
        map_vadd' := fun y x => add_assoc x y _ }
    exact (Frame.piecewise_norm sym.g).comp_affine tr (fun _ _ => Set.mem_univ _)
  choose s hs using h
  refine ⟨Finset.univ.biUnion s,?_⟩
  intro x hx y hy he
  funext u
  exact hs u _ hx _ hy fun l hl => he l (Finset.mem_biUnion.mpr ⟨u,Finset.mem_univ _,hl⟩)

include X in
theorem axes_mul (hz : z ∈ D) (h : H) (a : S ⊕ T) :
    axes sym (sym.move h a z) (actTag h a) * h = axes sym z a := by
  unfold axes
  rw [sym.physical]
  exact Frame.norm_mul sym.g (D := {z + sym.p a})
    (by rintro x (rfl : x = _); exact X.physical_free _ hz _) _ rfl h

theorem grid_move (hz : z ∈ D) (h : H) (a b : S ⊕ T) (x : Γ) :
    X.grid (axes sym (sym.move h a z)) (actTag h a) (actTag h b)
      (sym.rot h x + sym.δ h b - sym.δ h a) =
    X.grid (axes sym z) a b x := by
  unfold grid
  rw [← X.axes_mul hz h a,sym.rot_mul,sym.delta_mul,sym.delta_mul]
  apply congrArg X.π
  rw [map_sub,map_add]
  abel

end Geometry
end Rounding.Pattern.Symmetry
