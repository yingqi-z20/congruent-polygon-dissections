module

public import Rounding.ChooseTransport

@[expose] public section

/-! The selected optimization is invariant under any consistent
relabelling of the finite window. This includes infeasible input. -/

noncomputable section
namespace Rounding.Graph
open scoped Classical
open Selection

variable {V E V' E' I K U : Type}

theorem chooseFlow_congr {G : Graph V E} {G' : Graph V' E'}
    {s : Finset E} {s' : Finset E'} {f lo hi : E → ℝ} {f' lo' hi' : E' → ℝ}
    {A : I → E → ℝ} {A' : I → E' → ℝ} {T : Finset I} {c : E → K} {c' : E' → K}
    {u : V → U} {u' : V' → U}
    (hc : Set.InjOn c (s:Set E)) (hc' : Set.InjOn c' (s':Set E'))
    (hset : c '' (s:Set E) = c' '' (s':Set E'))
    (hu : Set.InjOn u (G.ends s)) (hu' : Set.InjOn u' (G'.ends s'))
    (hm : ∀ e ∈ s, ∀ e' ∈ s', c e = c' e' →
      u (G.src e) = u' (G'.src e') ∧ u (G.dst e) = u' (G'.dst e') ∧
      f e = f' e' ∧ lo e = lo' e' ∧ hi e = hi' e' ∧ ∀ i ∈ T, A i e = A' i e') :
    ∀ e ∈ s, ∀ e' ∈ s', c e = c' e' →
      G.chooseFlow s f lo hi A T c e = G'.chooseFlow s' f' lo' hi' A' T c' e' := by
  have h : Match G G' s s' f lo hi f' lo' hi' A A' T c c' u u' :=
    ⟨⟨hc,hc',hset⟩,hu,hu',hm⟩
  intro e he e' he' hcode
  obtain ⟨_,_,hf,_⟩ := hm e he e' he' hcode
  rw [chooseFlow,chooseFlow,ite_eq_left ⟨he,hc⟩,ite_eq_left ⟨he',hc'⟩,
    h.answers_eq,hcode,hf]

end Rounding.Graph
