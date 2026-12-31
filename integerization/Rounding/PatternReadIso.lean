module

public import Rounding.PatternReadBasic
public import Rounding.View

@[expose] public section

/-! Equal raw readings determine the labelled patch, including every internal edge. -/

noncomputable section
namespace Rounding.Pattern
open scoped Classical

variable {Γ : AddSubgroup ℂ} {I S T : Type} [Fintype I]
    {d B C L n : ℕ} {H : Type*} {D : Set ℂ} {P : Pattern Γ I S T} {z z' : ℂ}

namespace Reads

variable {f : I → ℂ → ℝ} {col : S ⊕ T → ℂ → Fin C} {port : I → ℂ → Fin B}
    {axes : ℂ → H}

/-- The additional steps are used only to test distances between vertices
of the patch. Their shortest paths can leave the patch itself. -/
def iso (h : P.Reads f col port axes (n + L + Cover.conflict B L) z z')
    (π₀ : H → (S ⊕ T) → (S ⊕ T) → Γ → Grid d)
    (A : Atlas (P.graph z) d B) (A' : Atlas (P.graph z') d B)
    (ha : ∀ x y k, A.ρ x y ≤ k ↔ (P.graph z).Link x y k)
    (ha' : ∀ x y k, A'.ρ x y ≤ k ↔ (P.graph z').Link x y k)
    (hπ : ∀ c x, A.π c x = π₀ (axes (z+(c.val.2:ℂ))) c.val.1 x.val.1 (x.val.2-c.val.2))
    (hπ' : ∀ c x, A'.π c x = π₀ (axes (z'+(c.val.2:ℂ))) c.val.1 x.val.1 (x.val.2-c.val.2))
    {x : P.V z} {x' : P.V z'} (hx : x.val = x'.val) (h₀ : x.val.2 = 0) :
    (A.patch x (P.labels z col port) (P.flow z f) n).Iso
      (A'.patch x' (P.labels z' col port) (P.flow z' f) n) L := by
  have hn : n ≤ n + L + Cover.conflict B L := by omega
  have tag := h.agree.mono hn
  have hu (u : A.ball x n) : u.val.val.2 ∈ P.steps (n + L + Cover.conflict B L) :=
    P.steps_mono hn (link_steps_of_zero h₀ ((ha x _ n).mp u.property))
  have he (e : A.induced x n) : e.val.val.2 ∈ P.steps (n + L + Cover.conflict B L) :=
    P.steps_mono hn (link_steps_of_zero h₀ ((ha x _ n).mp e.property.1))
  refine {
    vert := tag.vert A A' ha ha' hx h₀
    edge := tag.edge A A' ha ha' hx h₀
    src := fun _ => rfl
    dst := fun _ => rfl
    temp := fun u => h.colour _ (hu u) _
    port := fun e => h.number _ (he e) _
    initial := fun e => h.weight _ (he e) _
    chart := ?_
    tests := ?_
  }
  · intro u v
    change A.π u.val v.val = A'.π _ _
    rw [hπ,hπ',h.axis _ (hu u)]
    rfl
  · intro u v r hr
    have hd : n+r ≤ n + L + Cover.conflict B L := by omega
    exact tag.tests A A' ha ha' hx h₀ (h.agree.mono hd) u v

theorem run_eq (h : P.Reads f col port axes
      (View.radius B C L (Cover.J B d) + L + Cover.conflict B L) z z')
    (π₀ : H → (S ⊕ T) → (S ⊕ T) → Γ → Grid d)
    (A : Atlas (P.graph z) d B) (A' : Atlas (P.graph z') d B)
    (ha : ∀ x y k, A.ρ x y ≤ k ↔ (P.graph z).Link x y k)
    (ha' : ∀ x y k, A'.ρ x y ≤ k ↔ (P.graph z').Link x y k)
    (hπ : ∀ c x, A.π c x = π₀ (axes (z+(c.val.2:ℂ))) c.val.1 x.val.1 (x.val.2-c.val.2))
    (hπ' : ∀ c x, A'.π c x = π₀ (axes (z'+(c.val.2:ℂ))) c.val.1 x.val.1 (x.val.2-c.val.2))
    (hp : A.Proper (P.labels z col port) L) (hp' : A'.Proper (P.labels z' col port) L)
    (p : ℕ → Size) (hL : B ≤ L)
    (hfit : ∀ j < Cover.J B d, core B L + (p j).w ≤ outer B L)
    {e : P.E z} {e' : P.E z'} (he : e.val = e'.val) (h₀ : e.val.2 = 0) :
    A.roundFlow (P.labels z col port) L p (P.flow z f) e =
      A'.roundFlow (P.labels z' col port) L p (P.flow z' f) e' := by
  have hx : ((P.graph z).src e).val = ((P.graph z').src e').val := by
    change ((Sum.inl (P.src e.val.1) : S ⊕ T),e.val.2) =
      (Sum.inl (P.src e'.val.1),e'.val.2)
    rw [he]
  let u := h.iso π₀ A A' ha ha' hπ hπ' hx h₀
  exact Atlas.run_local hp hp' hL hfit u (Subtype.ext (Subtype.ext he))

end Reads
end Rounding.Pattern
