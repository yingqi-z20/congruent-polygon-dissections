module

public import Rounding.Integerize
public import Rounding.View

@[expose] public section
/-! The output of Lemma E as a finite table on finite induced patches. -/
noncomputable section
namespace Rounding
open scoped Classical
variable {V E : Type} {G : Graph V E} {d B C L R k : ℕ} {p : ℕ → Size}
    {M ε : ℝ} {f g : E → ℝ} {A : Atlas G d B} {t : Labels V E B C}

abbrev Code (d B C : ℕ) := View d B C (Cover.J B d)
def readRadius (d B C L : ℕ) := View.radius B C L (Cover.J B d)

/-- No real solution, paths, or decomposition are read. -/
def Atlas.inspect (A : Atlas G d B) (t : Labels V E B C) (L : ℕ) (p : ℕ → Size)
    (f : E → ℝ) (e : E) : Code d B C :=
  (A.patch (G.src e) t f (readRadius d B C L)).read L p (Cover.J B d)
    (A.central C L (Cover.J B d) e)

def Atlas.fromTable (A : Atlas G d B) (t : Labels V E B C) (L : ℕ) (p : ℕ → Size)
    (table : Finset (Code d B C)) (f : E → ℝ) (e : E) : ℝ :=
  if A.inspect t L p f e ∈ table then 1 else 0

def lookup (d B C L : ℕ) (p : ℕ → Size) : Finset (Code d B C) :=
  (View.finite_accept d B C L p).toFinset

theorem Atlas.lookup_eq (plan : Plan d B R M ε L p) (ht : A.Proper t L)
    (hf : Bounded B f) (hr : A.Rounded f (A.roundFlow t L p f)) :
    A.fromTable t L p (lookup d B C L p) f = A.roundFlow t L p f := by
  funext e
  have hm : A.inspect t L p f e ∈ lookup d B C L p ↔ A.roundFlow t L p f e = 1 :=
    (Set.Finite.mem_toFinset _).trans
      (Atlas.local_accept_iff ht plan.large plan.fits (fun e => (hf e).1) (fun e => (hf e).2) e)
  simp only [fromTable,hm]
  rcases hr.1 e with h|h <;> simp [h]

/-- Lemma E with an explicit uniform, finite set of accepted observations
for each size of the temporary palette. An observation is computed on
the induced graph of radius readRadius around the source. -/
theorem lemma_E (d B k : ℕ) (M ε : ℝ) (hd : 2 ≤ d) (hB : 1 ≤ B) (hε : 0 < ε) :
    ∃ L : ℕ, ∃ p : ℕ → Size, B ≤ L ∧
      ∀ C : ℕ, ∃ table : Finset (Code d B C),
        ∀ {V E : Type} {G : Graph V E} (A : Atlas G d B) (t : Labels V E B C),
          A.Proper t L → ∀ f g : E → ℝ, Bounded B f → Interior ε g →
          G.CircuitSum k M (f-g) → A.Rounded f (A.fromTable t L p table f) := by
  obtain ⟨L,p,h⟩ := plan_exists hd hB M hε (le_max_right (B*k) (newRadius B d))
  refine ⟨L,p,h.large,fun C => ⟨lookup d B C L p,?_⟩⟩
  intro V E G A t ht f g hf hg hz
  have hr := Atlas.roundFlow_correct h ht hf hg hz
  rwa [Atlas.lookup_eq h ht hf hr]

end Rounding
