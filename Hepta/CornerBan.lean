module
public import Hepta.CornerEdge

@[expose] public section
noncomputable section
namespace Hepta.Q42
open Complex
open scoped ComplexConjugate

open Set
variable {ρ x y : ℂ}


namespace Compass
variable (h : Compass ρ)
include h

/-- A short set cannot cover all outgoing vertex germs using only
direct motions whose rotation factors are distinct modulo seventh roots. -/
theorem ban {B : Set ℂ} {L : Layout 7} {ι : Type} {U T : ι → ℂ}
    (hb : IsClosed B) (hd : ∀ x∈B, ∀ y∈B, ‖x-y‖ < ‖diagonal ρ‖)
    (hu : ∀ i, ‖U i‖=1) (hi : Function.Injective (fun i => U i ^ 7))
    (hf : ∀ i w, w∈B → T i+U i*w∈frame 7 1) (hc : Corners L B U T) : False := by
  choose a w hw he using h.marks hb hu hf hc
  let f (i : Fin 7) := U (a i)/ρ^(6*i.val)
  have hp (i) : f i ^ 7 = U (a i)^7 := by unfold f; rw [div_pow,h.corner,div_one]
  have hm : Function.Injective f := by
    intro i j hh
    have ha : a i=a j := hi (by change U (a i)^7=U (a j)^7; rw [← hp,← hp,hh])
    unfold f at hh
    rw [ha,div_eq_mul_inv,div_eq_mul_inv] at hh
    have ht := inv_injective (mul_left_cancel₀ (norm_ne_zero_iff.mp ((hu _).trans_ne one_ne_zero)) hh)
    rw [pow_mul,pow_mul] at ht
    exact Fin.ext (h.seventh.pow_inj i.isLt j.isLt ht)
  have hs : Pairwise fun i j => 2*|(ρ^3).im| ≤ ‖f i-f j‖ :=
    fun i j hh => (hw i).separated (hw j) h (hm.ne hh)
  have ht := h.full_net f (fun i => (hw i).unit) hs 3 0
  rw [hp,hp] at ht
  have ha : a 3=a 0 := hi ht
  have hv := congrArg₂ (·-·) (he 3) (he 0)
  change T (a 3)+U (a 3)*w 3-(T (a 0)+U (a 0)*w 0)=ρ^18-ρ^0 at hv
  rw [ha,add_sub_add_left_eq_sub,← mul_sub,pow_zero] at hv
  have hh := hd _ (hw 3).mem _ (hw 0).mem
  rw [diagonal,← hv,norm_mul,hu,one_mul] at hh
  exact (lt_irrefl _ hh)

end Compass
end Hepta.Q42

