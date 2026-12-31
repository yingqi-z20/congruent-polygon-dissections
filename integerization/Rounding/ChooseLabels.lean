module

public import Rounding.ChooseBasic

@[expose] public section

/-! Transfer of finite sums and conservation tests under injective
local edge and vertex labels. A vertex outside the endpoint set
requires no label separation. -/

noncomputable section
namespace Rounding.Graph
open scoped Classical

variable {V V' E E' K U : Type}

/-- Conservation can be tested on the label space alone. -/
theorem bal_labels (G : Graph V E) (s : Finset E) (z : E → ℝ)
    (u : V → U) (hu : Set.InjOn u (G.ends s)) :
    G.Bal s z ↔ ∀ p : U → ℝ,
      ∑ e ∈ s, z e * (p (u (G.dst e)) - p (u (G.src e))) = 0 := by
  constructor
  · exact fun h p => h (p ∘ u)
  intro h p
  let q (k : U) := if hv : ∃ v ∈ G.ends s, u v = k then p hv.choose else 0
  have he (v : V) (hv : v ∈ G.ends s) : q (u v) = p v := by
    have hx : ∃ w ∈ G.ends s, u w = u v := ⟨v,hv,rfl⟩
    unfold q
    rw [dite_eq_left hx,hu hx.choose_spec.1 hv hx.choose_spec.2]
  refine Eq.trans (Finset.sum_congr rfl ?_) (h q)
  intro e he'
  rw [he (G.dst e) (.inr ⟨e,he',rfl⟩),he (G.src e) (.inl ⟨e,he',rfl⟩)]

namespace Selection

structure SameLabels (s : Finset E) (s' : Finset E') (c : E → K) (c' : E' → K) : Prop where
  left : Set.InjOn c (s:Set E)
  right : Set.InjOn c' (s':Set E')
  labels : c '' (s:Set E) = c' '' (s':Set E')

def Agree (s : Finset E) (s' : Finset E') (c : E → K) (c' : E' → K)
    (F : E → ℝ) (F' : E' → ℝ) : Prop :=
  ∀ e ∈ s, ∀ e' ∈ s', c e = c' e' → F e = F' e'

variable {s : Finset E} {s' : Finset E'} {c : E → K} {c' : E' → K}
  {F : E → ℝ} {F' : E' → ℝ}

theorem Agree.symm (h : Agree s s' c c' F F') : Agree s' s c' c F' F :=
  fun e' he' e he h' => (h e he e' he' h'.symm).symm

namespace SameLabels
variable (h : SameLabels s s' c c')
include h

theorem symm : SameLabels s' s c' c := ⟨h.right,h.left,h.labels.symm⟩

theorem mate (e' : E') (he' : e' ∈ s') : ∃ e ∈ s, c e = c' e' :=
  (show c' e' ∈ c '' (s:Set E) by rw [h.labels]; exact ⟨e',he',rfl⟩)

theorem sum_eq (hf : Agree s s' c c' F F') :
    ∑ e ∈ s, F e = ∑ e' ∈ s', F' e' := by
  choose j hj hcode using h.symm.mate
  apply Finset.sum_bij j hj
  · intro e he d hd heq
    exact h.left he hd ((hcode e he).symm.trans ((congrArg c' heq).trans (hcode d hd)))
  · intro d hd
    obtain ⟨e,he,hh⟩ := h.mate d hd
    exact ⟨e,he,h.right (hj e he) hd ((hcode e he).trans hh)⟩
  exact fun e he => hf e he _ (hj e he) (hcode e he).symm

theorem encode_eq (hf : Agree s s' c c' F F') : encode s c F = encode s' c' F' := by
  funext k
  unfold encode
  apply h.sum_eq
  intro e he e' he' heq
  simp only [heq,hf e he e' he' heq]

/-- Copy a vector using matching labels and prescribe the exterior freely. -/
theorem copy (F : E → ℝ) (f' : E' → ℝ) :
    ∃ F' : E' → ℝ, Agree s s' c c' F F' ∧ ∀ e' ∉ s', F' e' = f' e' := by
  refine ⟨fun e' => if e' ∈ s' then encode s c F (c' e') else f' e',?_,
    fun _ he' => ite_eq_right he'⟩
  intro e he e' he' heq
  simp only [ite_eq_left he',← heq,encode_at h.left F he]

theorem bal {G : Graph V E} {G' : Graph V' E'} {u : V → U} {u' : V' → U}
    (hu : Set.InjOn u (G.ends s)) (hu' : Set.InjOn u' (G'.ends s'))
    (heq : ∀ e ∈ s, ∀ e' ∈ s', c e = c' e' →
      u (G.src e) = u' (G'.src e') ∧ u (G.dst e) = u' (G'.dst e'))
    (hf : Agree s s' c c' F F') (hb : G.Bal s F) : G'.Bal s' F' := by
  rw [G.bal_labels s F u hu] at hb
  rw [G'.bal_labels s' F' u' hu']
  intro p
  refine Eq.trans (h.symm.sum_eq ?_) (hb p)
  intro e' he' e he hh
  obtain ⟨ha,hd⟩ := heq _ he _ he' hh.symm
  simp only [ha,hd,hf _ he _ he' hh.symm]

end SameLabels
end Selection
end Rounding.Graph
