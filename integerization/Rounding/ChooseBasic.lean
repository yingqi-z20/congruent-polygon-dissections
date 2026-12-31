module

public import Rounding.EnergyBasic

@[expose] public section

/-! Selection from the set of minimizing integral flows. Encoding every
minimizer in a common label space fixes the choice across windows.
No ordering or finiteness assumption on the ambient graph is used. -/

noncomputable section
namespace Rounding.Graph
open scoped Classical

variable {V E I K : Type}

/-- The set of all endpoints of edges of the window. -/
def ends (G : Graph V E) (s : Finset E) : Set V :=
  G.src '' (s:Set E) ∪ G.dst '' (s:Set E)

namespace Selection

def encode (s : Finset E) (c : E → K) (F : E → ℝ) (k : K) : ℝ :=
  ∑ e ∈ s, if c e = k then F e else 0

theorem encode_at {s : Finset E} {c : E → K} (hc : Set.InjOn c (s:Set E))
    (F : E → ℝ) {e : E} (he : e ∈ s) : encode s c F (c e) = F e := by
  unfold encode
  rw [Finset.sum_eq_single_of_mem e he,ite_eq_left rfl]
  intro i hi hne
  exact ite_eq_right (fun h => hne (hc hi he h))

theorem encode_off (s : Finset E) (c : E → K) (F : E → ℝ)
    {k : K} (hk : k ∉ c '' (s:Set E)) : encode s c F k = 0 :=
  Finset.sum_eq_zero fun i hi => ite_eq_right (fun h => hk ⟨i,hi,h⟩)

def answers (G : Graph V E) (s : Finset E) (f lo hi : E → ℝ)
    (A : I → E → ℝ) (T : Finset I) (c : E → K) : Set (K → ℝ) :=
  encode s c '' {F | G.Minimizes s f lo hi A T F}

theorem answers_finite (G : Graph V E) (s : Finset E) (f lo hi : E → ℝ)
    (A : I → E → ℝ) (T : Finset I) (c : E → K) :
    (answers G s f lo hi A T c).Finite := by
  apply Set.Finite.image
  exact (G.legal_finite s f lo hi).subset (fun _ h => h.legal)

/-- A fixed choice at the level of the common label type. Equality of
the sets of answers entails equality of the selected label vectors. -/
def pick (S : Set (K → ℝ)) (k : K) (fallback : ℝ) : ℝ :=
  if h : S.Nonempty then h.some k else fallback

end Selection

open Selection

/-- Use the original flow outside the window, or on invalid input.
When the labels are injective and the constraints are feasible, all
entries come from one common minimizing vector. -/
def chooseFlow (G : Graph V E) (s : Finset E) (f lo hi : E → ℝ)
    (A : I → E → ℝ) (T : Finset I) (c : E → K) (e : E) : ℝ :=
  if e ∈ s ∧ Set.InjOn c (s:Set E) then pick (answers G s f lo hi A T c) (c e) (f e)
  else f e

theorem chooseFlow_off (G : Graph V E) (s : Finset E) (f lo hi : E → ℝ)
    (A : I → E → ℝ) (T : Finset I) (c : E → K) {e : E} (he : e ∉ s) :
    G.chooseFlow s f lo hi A T c e = f e := by
  simp [chooseFlow,he]

theorem chooseFlow_no_legal (G : Graph V E) (s : Finset E) (f lo hi : E → ℝ)
    (A : I → E → ℝ) (T : Finset I) (c : E → K) (hn : ¬∃ F, G.Legal s f lo hi F) :
    G.chooseFlow s f lo hi A T c = f := by
  have h : ¬(answers G s f lo hi A T c).Nonempty := by
    rintro ⟨_,F,hF,rfl⟩
    exact hn ⟨F,hF.legal⟩
  funext e
  simp [chooseFlow,pick,h]

theorem chooseFlow_minimizes (G : Graph V E) (s : Finset E) (f lo hi : E → ℝ)
    (A : I → E → ℝ) (T : Finset I) (c : E → K)
    (hc : Set.InjOn c (s:Set E)) (hex : ∃ F, G.Legal s f lo hi F) :
    G.Minimizes s f lo hi A T (G.chooseFlow s f lo hi A T c) := by
  have h : (answers G s f lo hi A T c).Nonempty := by
    obtain ⟨F,hF⟩ := G.exists_minimizer s f lo hi A T hex
    exact ⟨_,F,hF,rfl⟩
  obtain ⟨F,hF,he⟩ := h.some_mem
  have hsel : G.chooseFlow s f lo hi A T c = F := by
    funext e
    by_cases he' : e ∈ s
    · rw [chooseFlow,ite_eq_left ⟨he',hc⟩,pick,dite_eq_left h,← he,encode_at hc F he']
    rw [chooseFlow_off G s f lo hi A T c he']
    exact (hF.legal.2.2.2 e he').symm
  exact hsel.symm ▸ hF

end Rounding.Graph
