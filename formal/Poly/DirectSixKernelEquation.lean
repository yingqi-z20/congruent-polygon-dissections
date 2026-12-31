/- Adapted from ../../heptagon5/formal/Hepta/Equation.lean, using the
   endpoint formula and additive lemmas from dtq1997/polygon-dissection,
   RegThree, cca097a75c1275f8a2d561c9a6cfe4070d8b05ca, Apache-2.0.
   See ../../heptagon5/formal/NOTICE and ../../heptagon5/formal/LICENSE. -/
module

public import Poly.CommonPartner
public import Hepta.Equation

@[expose] public section

/-! The oriented endpoint equation of §1 in 奇数边形六等分的反射必要性.md.
All rotations of the ambient plane are allowed. We use the sign convention
of Hepta.tip, namely terminal endpoint minus initial endpoint. -/

noncomputable section
namespace Poly.DirectSix
open Hepta Set Complex AddMonoidAlgebra

variable {n k : ℕ}

theorem direct_equation (D : Dissection n k) (hn : 5 ≤ n)
    (u : Fin k → Circle) (t : Fin k → ℂ)
    (hf : ∀ i z, D.f i z = (u i:ℂ)*z+t i) (j : ℕ) (y : Circle) :
    ∑ i, X ((y:ℂ)*t i) * tips (turn (y*u i) D.P) (rayDir n j) =
    edge (root n) j * hit n y 0 + opp (root n) j * hit n (-y) 0 := by
  have hd := rayDir_ne hn j
  have hp (i) : D.part i = shift (t i) (turn (u i) D.P) := by
    simp only [Dissection.part,shift,turn,image_image]
    apply image_congr
    intro z _
    rw [hf,add_comm]
  apply AddMonoidAlgebra.ext
  ext z
  have he := D.sum_tip_image (viewIso (false,y)) z hd
  rw [viewIso_frame] at he
  have ht := tip_frame (o := 0) hn (Circle.norm_coe y) (frame_body (by omega) D.full y) j z
  simp only [mul_zero,shift_zero,row] at ht
  rw [← ht,← he, coeff_sum, _root_.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [viewIso_image, hp i, shift_coeff, (D.shape.turned _).coeff hd]
  change _ = tip (turn y (shift _ _)) _ _
  rw [turn_shift,turn_turn,tip_shift]

/-- The six-placement form used in the reflection obstruction. -/
theorem equation (D : Dissection n 6) (hn : 5 ≤ n) (_ho : Odd n) (_h3 : ¬ 3 ∣ n)
    (u : Fin 6 → Circle) (t : Fin 6 → ℂ) (hf : ∀ i z, D.f i z = (u i:ℂ)*z+t i)
    (j : ℕ) (y : Circle) :
    ∑ i, X ((y:ℂ)*t i) * tips (turn (y*u i) D.P) (rayDir n j) =
    edge (root n) j * hit n y 0 + opp (root n) j * hit n (-y) 0 :=
  direct_equation D hn u t hf j y

end Poly.DirectSix
