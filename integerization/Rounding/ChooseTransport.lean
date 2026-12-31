module

public import Rounding.ChooseLabels

@[expose] public section

/-! Local correspondence of legal flows, energies and minimizers.
The data may range over different ambient vertex and edge types. -/

noncomputable section
namespace Rounding.Graph.Selection
open scoped Classical

variable {V E V' E' I K U : Type}

structure Match (G : Graph V E) (G' : Graph V' E')
    (s : Finset E) (s' : Finset E') (f lo hi : E → ℝ) (f' lo' hi' : E' → ℝ)
    (A : I → E → ℝ) (A' : I → E' → ℝ) (T : Finset I)
    (c : E → K) (c' : E' → K) (u : V → U) (u' : V' → U) : Prop where
  edges : SameLabels s s' c c'
  left : Set.InjOn u (G.ends s)
  right : Set.InjOn u' (G'.ends s')
  data : ∀ e ∈ s, ∀ e' ∈ s', c e = c' e' →
    u (G.src e) = u' (G'.src e') ∧ u (G.dst e) = u' (G'.dst e') ∧
    f e = f' e' ∧ lo e = lo' e' ∧ hi e = hi' e' ∧ ∀ i ∈ T, A i e = A' i e'

namespace Match

variable {G : Graph V E} {G' : Graph V' E'}
    {s : Finset E} {s' : Finset E'} {f lo hi F : E → ℝ} {f' lo' hi' F' : E' → ℝ}
    {A : I → E → ℝ} {A' : I → E' → ℝ} {T : Finset I} {c : E → K} {c' : E' → K}
    {u : V → U} {u' : V' → U}
    (h : Match G G' s s' f lo hi f' lo' hi' A A' T c c' u u')

include h

theorem symm : Match G' G s' s f' lo' hi' f lo hi A' A T c' c u' u := by
  refine ⟨h.edges.symm,h.right,h.left,?_⟩
  intro e' he' e he hcode
  obtain ⟨hs,hd,hf,hl,hh,ha⟩ := h.data _ he _ he' hcode.symm
  exact ⟨hs.symm,hd.symm,hf.symm,hl.symm,hh.symm,fun i hi' => (ha i hi').symm⟩

theorem difference (hF : Agree s s' c c' F F') :
    Agree s s' c c' (F-f) (F'-f') := by
  intro e he e' he' hcode
  obtain ⟨_,_,hf,_⟩ := h.data _ he _ he' hcode
  rw [Pi.sub_apply,Pi.sub_apply,hf,hF _ he _ he' hcode]

theorem legal (hF : G.Legal s f lo hi F) :
    ∃ F' : E' → ℝ, Agree s s' c c' F F' ∧ G'.Legal s' f' lo' hi' F' := by
  obtain ⟨Y,hy,hout⟩ := h.edges.copy F f'
  refine ⟨Y,hy,?_,?_,?_,hout⟩
  · intro e' he'
    obtain ⟨e,he,hcode⟩ := h.edges.mate e' he'
    rw [← hy _ he _ he' hcode]
    exact hF.1 e he
  · refine h.edges.bal h.left h.right ?_ (h.difference hy) hF.2.1
    intro e he e' he' hcode
    obtain ⟨ha,hb,_⟩ := h.data _ he _ he' hcode
    exact ⟨ha,hb⟩
  · intro e' he'
    obtain ⟨e,he,hcode⟩ := h.edges.mate e' he'
    obtain ⟨_,_,_,hl,hh,_⟩ := h.data _ he _ he' hcode
    rw [← hy _ he _ he' hcode,← hl,← hh]
    exact hF.2.2.1 e he

theorem energy_eq (hF : Agree s s' c c' F F') :
    energy s A T (F-f) = energy s' A' T (F'-f') := by
  apply Finset.sum_congr rfl
  intro i hi'
  apply congrArg (fun x : ℝ => x^2)
  apply h.edges.sum_eq
  intro e he e' he' hcode
  obtain ⟨_,_,_,_,_,ha⟩ := h.data _ he _ he' hcode
  exact congrArg₂ (· * ·) (h.difference hF _ he _ he' hcode) (ha i hi')

theorem minimizes (hF : G.Minimizes s f lo hi A T F) :
    ∃ F' : E' → ℝ, Agree s s' c c' F F' ∧ G'.Minimizes s' f' lo' hi' A' T F' := by
  obtain ⟨Y,hy,hY⟩ := h.legal hF.legal
  refine ⟨Y,hy,hY,fun Z hZ => ?_⟩
  obtain ⟨X,hx,hX⟩ := h.symm.legal hZ
  rw [← h.energy_eq hy,h.symm.energy_eq hx]
  exact hF.minimal X hX

theorem answers_subset :
    answers G s f lo hi A T c ⊆ answers G' s' f' lo' hi' A' T c' := by
  rintro _ ⟨X,hX,rfl⟩
  obtain ⟨Y,hy,hY⟩ := h.minimizes hX
  exact ⟨Y,hY,(h.edges.encode_eq hy).symm⟩

theorem answers_eq :
    answers G s f lo hi A T c = answers G' s' f' lo' hi' A' T c' :=
  Set.Subset.antisymm h.answers_subset h.symm.answers_subset

end Match
end Rounding.Graph.Selection
