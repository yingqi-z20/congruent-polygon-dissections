module
public import Hepta.Kernel

@[expose] public section
noncomputable section
namespace Hepta
open Set Complex Function AddMonoidAlgebra
open scoped ComplexConjugate

/-- A normalized placement moves the whole tile, with the translation applied last. -/
structure Placement where
  rev : Bool
  u : Circle
  t : ℂ

namespace Placement

def image (g : Placement) (Q : Set ℂ) : Set ℂ := shift g.t (turn g.u (reflect g.rev Q))
def perm (g : Placement) := follow g.rev g.u
def vec (g : Placement) (v : View) := vect v g.t

end Placement

def viewIso (v : View) : Iso :=
  (if v.1 then conjLIE.toIsometryEquiv else IsometryEquiv.refl ℂ).trans
    (rotation v.2).toIsometryEquiv

theorem viewIso_image (v : View) (P : Set ℂ) : viewIso v '' P = view v P := by
  rcases v with ⟨_|_,u⟩
  · rfl
  · exact (image_image (fun z : ℂ => (u:ℂ) * z) (starRingEnd ℂ) P).symm

theorem viewIso_frame (v : View) (n : ℕ) : viewIso v '' frame n 1 = frame n v.2 := by
  rw [viewIso_image]
  rcases v with ⟨_|_,u⟩ <;> simp [view, reflect, turn_frame]

/-! The translation and angular equations for all Euclidean isometries. -/
namespace Layout

variable (L : Layout 7)

def realizes (g : Fin 5 → Placement) := ∀ i, L.part i = (g i).image L.P

theorem choose_placements : ∃ g, L.realizes g := by
  choose u b H using (fun i => iso_form (L.f i))
  refine ⟨fun i => ⟨b i,u i,L.f i 0⟩, fun i => ?_⟩
  cases hb : b i <;> simp only [part, Placement.image, shift,turn,reflect,flip,
    image_image,hb,eq_self,Bool.false_eq_true,ite_false,ite_true] <;>
    exact congrArg (fun f => f '' L.P) (funext (by simpa [hb] using H i))

def boundary (j : ℕ) (v : View) := tips (view v L.P) (rayDir 7 j)

theorem equation {g : Fin 5 → Placement} (hg : L.realizes g) (j : ℕ) (v : View) :
    act (fun i => (g i).perm) (fun i => (g i).vec) (L.boundary j) v =
      edge (root 7) j * hit 7 v.2 0 + opp (root 7) j * hit 7 (-v.2) 0 := by
  have hd := rayDir_ne (by decide : 5 ≤ 7) j
  apply AddMonoidAlgebra.ext
  ext z
  have he := L.sum_tip_image (viewIso v) z hd
  rw [viewIso_frame] at he
  have ht := tip_frame (o := 0) (by decide : 5 ≤ 7) (Circle.norm_coe v.2)
    (frame_body (by decide) L.full v.2) j z
  simp only [mul_zero,shift_zero,row] at ht
  rw [← ht,← he, act,coeff_sum, _root_.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [viewIso_image,hg i, Placement.image, view_step, tip_shift, shift_coeff, boundary,
      (L.shape.viewed _).coeff hd]
  rfl

theorem shifted_kernel {g : Fin 5 → Placement} (hg : L.realizes g) :
    ∃ W, Kernel (fun i => (g i).perm) (fun i => (g i).vec) W := by
  refine endpoint_kernel (F := L.boundary) (A := fun v => hit 7 v.2 0)
    (B := fun v => hit 7 (-v.2) 0) (count_views (by decide) (by decide)) ?_ (L.equation hg)
  exact fun j => L.shape.finite_views (rayDir_ne (by decide : 5 ≤ 7) j)

theorem angular_kernel {g : Fin 5 → Placement} (hg : L.realizes g) :
    ∃ f : View → ℂ, HasFiniteSupport f ∧ f ≠ 0 ∧ ∀ v, ∑ i, f ((g i).perm v) = 0 := by
  obtain ⟨_,h⟩ := L.shifted_kernel hg
  exact h.angular

end Layout
end Hepta
