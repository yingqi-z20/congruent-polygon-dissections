module
public import Hepta.MixWing

@[expose] public section
noncomputable section
namespace Hepta.Mirror.Hub
open Complex Jet
open scoped ComplexConjugate

open Gr Finset
variable (M : Hub) {j k : ℕ}

open Petal
open scoped Classical
variable {p : ℂ} (w : Germ M.L p) (g : Iso)

open Gap

open Mix Q42
open Filter hiding pi
open Real (pi)

variable {x y : ℝ}

theorem asymmetric_bend (hr : M.rev=true) :
    ∃ (p : ℂ) (w : Germ M.L p) (i : Fin 5), p^7=1 ∧
      M.q w (M.L.f i).symm 1 false=1 ∧ M.q w (M.L.f i).symm M.bend true=0 := by
  have hh : 9<M.h := by have := M.six hr;have := M.nine;omega
  apply M.asymmetric hh (show M.bend^M.h=1 by
    rw [bend,mul_pow,M.roots.1,M.roots.2.1,one_mul])
  · rw [thirdU,hr,ite_eq_left rfl,bend,mul_pow]
    intro he
    exact M.tilt_seventh.2.1 (mul_left_cancel (he.symm.trans (mul_one _).symm))
  rw [thirdU,hr,ite_eq_left rfl,bend,mul_pow]
  intro he
  exact M.tilt_seventh.1 (mul_right_cancel (he.symm.trans (one_mul _).symm))

theorem of_conjugate {z : ℂ} (he : (conj z)^7=1) : z^7=1 := by
  rw [← map_pow,map_eq_one_iff _ (RingHom.injective _)] at he
  exact he

/-- A mixed direct pair straddling the reflected direction cannot be close. -/
theorem not_short (h : M.Steps x y) : 2/21≤x+y := by
  by_contra! hs
  obtain ⟨p,w,i,hp,he,hf⟩ := M.asymmetric_bend h.flip
  let g := (M.L.f i).symm
  have ht : (M.L.f i (g p))^7=1 := by rw [show g=(M.L.f i).symm from rfl,
    IsometryEquiv.apply_symm_apply,hp]
  have h₀ := M.rim w g h hs he hf
  obtain ⟨h₁,h₂,h₃⟩ := M.inner_block w g h hs he hf
  generalize g p=z at ht h₀ h₁ h₂ h₃
  have hc : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 := by omega
  rcases hc with rfl|rfl|rfl|rfl|rfl
  · rw [M.single] at ht; exact h₀ ht
  · rw [M.paired,M.single] at ht;exact h₀ (of_conjugate ht)
  · rw [M.left] at ht;exact h₂ ht
  · rw [M.right] at ht;exact h₃ ht
  rw [M.third,h.flip,swapConj_true] at ht
  exact h₁ (of_conjugate ht)

end Hepta.Mirror.Hub

