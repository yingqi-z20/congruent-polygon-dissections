module

public import Existence.Nine.GeoBasic

/-! The three source layers, one target layer, and eighteen physical vectors
form a translation pattern with the regular left action on its labels. -/

@[expose] public section
noncomputable section
namespace Existence.Nine
open Rounding

def lam : ℂ := vv * U^7 * (U^2 + U^7)^3

theorem vv_Γ : vv ∈ Γ := by simpa using mem_gen vv U 0

theorem norm_gf (h : H) (x : ℂ) : ‖gf h x‖ = ‖x‖ := by
  rw [← g_apply]
  exact (g h).norm_map x

def pat : Pattern Γ H (ZMod 3) Unit where
  src i := i • (0 : ZMod 3)
  dst _ := ()
  v i := ⟨gf i vv, gf_Γ i vv_Γ⟩
  legal i := {x | x ∈ P ∧ x + gf i vv ∈ Y}
  source _ := P
  target _ := Y
  ends _ _ hx := hx

def sym : pat.Symmetry H D :=
  Pattern.Symmetry.linear pat D g
    (fun h a ha => by rw [g_apply]; exact gf_Γ h ha)
    (fun h x => by rw [g_apply, gf_D])
    (fun h i => mul_smul h i (0 : ZMod 3))
    (fun _ _ => Subsingleton.elim _ _)
    (fun h i => by
      change gf (h*i) vv = g h (gf i vv)
      rw [gf_mul, g_apply])
    (fun h s x _ => by rw [g_apply]; exact gf_P h x)
    (fun h t x _ => by rw [g_apply]; exact gf_Y h x)
    (fun h i x _ => by
      change g h x ∈ P ∧ g h x + gf (h*i) vv ∈ Y ↔ x ∈ P ∧ x + gf i vv ∈ Y
      rw [g_apply, gf_mul, ← gf_add, gf_P, gf_Y])

theorem sym_move (h : H) (a : ZMod 3 ⊕ Unit) (x : ℂ) : sym.move h a x = gf h x := by
  rw [Pattern.Symmetry.move_apply]
  change g h x + 0 = _
  rw [add_zero, g_apply]

namespace Route
variable {s t u : ZMod 3} {x y z : ℂ} {m n : ℕ}

theorem map (r : Route s x t y n) (h : H) : Route (h • s) (gf h x) (h • t) (gf h y) n := by
  induction r with
  | refl => exact .refl _ _
  | step i j hx ht he hy _ ih =>
    rw [← mul_smul]
    rw [← mul_smul] at ih
    refine .step (h*i) (h*j) ((gf_P _ _).mpr hx) ?_ ?_ ((gf_P _ _).mpr hy) ih
    · rwa [gf_mul, ← gf_add, gf_Y]
    · rw [gf_mul, gf_mul, ← gf_add, ← gf_add, he]

theorem trans (r : Route s x t y m) (r' : Route t y u z n) : Route s x u z (m+n) := by
  induction r with
  | refl => rw [zero_add]; exact r'
  | step i j hx ht he hy _ ih =>
    rw [Nat.succ_add]
    exact .step i j hx ht he hy (ih r')

theorem rev (r : Route s x t y n) : Route t y s x n := by
  induction r with
  | refl => exact .refl _ _
  | step i j hx ht he hy _ ih =>
    exact ih.trans (.step j i hy (he ▸ ht) he.symm hx (.refl _ _))

end Route
end Existence.Nine
