module

public import Poly.Basic

@[expose] public section

/-!
# Swept strips

The vertices `p 0, …, p m` form a polygonal path. Translating it along
`w` sweeps out a finite family of nondegenerate closed parallelograms.
Their interiors are required to be disjoint. No restrictions are placed
on edge lengths, turning angles, orientation, or the number of bends.
-/

noncomputable section
namespace Poly.HexStrip
open Set Hepta

def para (p u v : ℂ) : Set ℂ :=
  {z | ∃ a ∈ Icc (0:ℝ) 1, ∃ b ∈ Icc (0:ℝ) 1, z = p + a • u + b • v}

structure Strip (P : Set ℂ) where
  m : ℕ
  pos : 0 < m
  p : ℕ → ℂ
  w : ℂ
  wn : w ≠ 0
  nonparallel : ∀ i : Fin m, height w (p (i.val+1) - p i.val) ≠ 0
  tiling : Tiling P (fun i : Fin m => para (p i.val) w (p (i.val+1) - p i.val))

def StripDissection (n k : ℕ) : Prop := ∃ D : Dissection n k, Nonempty (Strip D.P)

end Poly.HexStrip
