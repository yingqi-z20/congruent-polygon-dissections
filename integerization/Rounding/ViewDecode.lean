module

public import Rounding.ViewMatch

@[expose] public section

/-! One lookup table works simultaneously for all input graph types. -/

noncomputable section
namespace Rounding
open scoped Classical

namespace View
variable {d B C L i : ℕ}

def realizes (L : ℕ) (p : ℕ → Size) (v : View d B C i) (x : ℝ) : Prop :=
  ∃ (V E : Type) (G : Graph V E) (A : Atlas G d B) (t : Labels V E B C)
    (f : E → ℝ) (e : E), A.Proper t L ∧ A.view t L p f i e = v ∧ A.run t L p f i e = x

/-- The value at a realised view is uniquely determined by the view itself. -/
def decode (L : ℕ) (p : ℕ → Size) (v : View d B C i) : ℝ :=
  if h : ∃ x, realizes L p v x then h.choose else 0

/-- The graph of the decoder on the finite alphabet allowed by the integer bound. -/
def table (d B C L : ℕ) (p : ℕ → Size) (i : ℕ) : Set (View d B C i × ℝ) :=
  (fun v => (v, decode L p v)) '' alphabet d B C L p (initial B) i

theorem finite_table (d B C L : ℕ) (p : ℕ → Size) (i : ℕ) :
    (table d B C L p i).Finite :=
  (finite_alphabet d B C L p (finite_initial B) i).image _

/-- The final binary output is given by a finite set of accepting views. -/
def accept (d B C L : ℕ) (p : ℕ → Size) : Set (View d B C (Cover.J B d)) :=
  {v ∈ alphabet d B C L p (initial B) (Cover.J B d) | decode L p v = 1}

theorem finite_accept (d B C L : ℕ) (p : ℕ → Size) : (accept d B C L p).Finite :=
  (finite_alphabet d B C L p (finite_initial B) _).subset (fun _ hv => hv.1)

end View

namespace Atlas
variable {V E : Type} {G : Graph V E} {d B C L i : ℕ} {A : Atlas G d B}
  {t : Labels V E B C} {f : E → ℝ} {p : ℕ → Size}

theorem decode_view (h : A.Proper t L) (hL : B ≤ L)
    (hp : ∀ j < i, core B L + (p j).w ≤ outer B L) (f : E → ℝ) (e : E) :
    View.decode L p (A.view t L p f i e) = A.run t L p f i e := by
  have hx : ∃ x, View.realizes L p (A.view t L p f i e) x :=
    ⟨_, V, E, G, A, t, f, e, h, rfl, rfl⟩
  rw [View.decode, dite_eq_left hx]
  obtain ⟨_, _, _, A', t', f', e', h', hv, heq⟩ := hx.choose_spec
  exact heq.symm.trans (run_congr h' h hL hp hv)

theorem table_iff (h : A.Proper t L) (hL : B ≤ L)
    (hp : ∀ j < i, core B L + (p j).w ≤ outer B L)
    (hf : ∀ e, ∃ z : ℤ, f e = z) (hb : ∀ e, |f e| ≤ (B : ℝ)) (e : E) (x : ℝ) :
    (A.view t L p f i e, x) ∈ View.table d B C L p i ↔ A.run t L p f i e = x := by
  rw [← decode_view h hL hp f e]
  constructor
  · rintro ⟨v, _, heq⟩
    obtain ⟨rfl, hx⟩ := Prod.mk.inj heq
    exact hx
  · intro hx
    exact ⟨_, A.view_mem t L p (fun a => View.mem_initial (hf a) (hb a)) i e,
      Prod.ext rfl hx⟩

theorem accept_iff (h : A.Proper t L) (hL : B ≤ L)
    (hp : ∀ j < Cover.J B d, core B L + (p j).w ≤ outer B L)
    (hf : ∀ e, ∃ z : ℤ, f e = z) (hb : ∀ e, |f e| ≤ (B : ℝ)) (e : E) :
    A.view t L p f (Cover.J B d) e ∈ View.accept d B C L p ↔ A.roundFlow t L p f e = 1 := by
  have hv := A.view_mem t L p (fun a => View.mem_initial (hf a) (hb a)) (Cover.J B d) e
  simp only [View.accept, Set.mem_ofPred_eq, hv, true_and, decode_view h hL hp, roundFlow]

end Atlas
end Rounding
