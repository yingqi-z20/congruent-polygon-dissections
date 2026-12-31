module

public import Rounding.Rule
public import Mathlib.Data.Set.Finite.Powerset

@[expose] public section

/-! A finite description of each round of the local algorithm.

The current edge points to its labelled neighbourhood. Entries store only
the two endpoint labels, port, centre colour, chart coordinates and the
previous view. In particular no entry refers to a real feasible flow.
All graph carriers disappear from the type of a view. -/

noncomputable section
namespace Rounding
open scoped Classical

namespace View

abbrev Entry (d B C : ℕ) (X : Type) :=
  Fin C × (Fin C × Fin B) × Fin C × Grid d × Grid d × X

abbrev Stage (d B C : ℕ) (X : Type) :=
  X × (Fin C × Fin B) × Set (Entry d B C X)

end View

def View (d B C : ℕ) : ℕ → Type :=
  Nat.rec (motive := fun _ => Type) ℝ (fun _ X => View.Stage d B C X)

namespace View

/-- All initial edge values allowed by the uniform integer bound. -/
def initial (B : ℕ) : Set ℝ :=
  (fun z : ℤ => (z : ℝ)) '' Set.Icc (-(B : ℤ)) (B : ℤ)

theorem finite_initial (B : ℕ) : (initial B).Finite :=
  (Set.finite_Icc _ _).image _

theorem mem_initial {x : ℝ} {B : ℕ} (hx : ∃ z : ℤ, x = z) (hb : |x| ≤ (B : ℝ)) :
    x ∈ initial B := by
  obtain ⟨z, rfl⟩ := hx
  refine ⟨z, ?_, rfl⟩
  rw [Set.mem_Icc]
  exact_mod_cast abs_le.mp hb

def alphabet (d B C L : ℕ) (p : ℕ → Size) (S : Set ℝ) : (i : ℕ) → Set (View d B C i)
  | 0 => S
  | i+1 =>
    let T := alphabet d B C L p S i
    let src : Set (Grid d) := box (0 : Grid d) (core B L + (p i).w)
    let dst : Set (Grid d) := box (0 : Grid d) ((p i).extent B L)
    T ×ˢ Set.univ ×ˢ 𝒫 (Set.univ ×ˢ Set.univ ×ˢ Set.univ ×ˢ src ×ˢ dst ×ˢ T)

theorem finite_alphabet (d B C L : ℕ) (p : ℕ → Size) {S : Set ℝ} (hS : S.Finite) (i : ℕ) :
    (alphabet d B C L p S i).Finite := by
  induction i with
  | zero => exact hS
  | succ i ih =>
    rw [alphabet]
    exact ih.prod (Set.finite_univ.prod (Set.finite_univ.prod
      (Set.finite_univ.prod (Set.finite_univ.prod ((Finset.finite_toSet _).prod
        ((Finset.finite_toSet _).prod ih))))).powerset)

end View

namespace Atlas
variable {V E X : Type} {G : Graph V E} {d B C : ℕ}
    (A : Atlas G d B) (t : Labels V E B C)

def viewEntry (v : E → X) (c : V) (a : E) : View.Entry d B C X :=
  (t.temp c, t.edge G a, t.temp (G.dst a), A.π c (G.src a), A.π c (G.dst a), v a)

/-- Records of all edges in the active window that contains the queried edge.
An untouched edge sees the empty set. -/
def scene (L i : ℕ) (p : Size) (v : E → X) (e : E) : Set (View.Entry d B C X) :=
  {r | ∃ c, A.active t L i c ∧ e ∈ A.edges c (core B L + p.w) ∧
    ∃ a ∈ A.edges c (core B L + p.w), A.viewEntry t v c a = r}

def view (L : ℕ) (p : ℕ → Size) (f : E → ℝ) : (i : ℕ) → E → View d B C i
  | 0 => f
  | i+1 => fun e => (view L p f i e, t.edge G e, A.scene t L i (p i) (view L p f i) e)

theorem view_mem (L : ℕ) (p : ℕ → Size) {f : E → ℝ} {S : Set ℝ}
    (hf : ∀ e, f e ∈ S) (i : ℕ) (e : E) :
    A.view t L p f i e ∈ View.alphabet d B C L p S i := by
  induction i generalizing e with
  | zero => exact hf e
  | succ i ih =>
    rw [view, View.alphabet]
    refine ⟨ih e, Set.mem_univ _, ?_⟩
    rintro _ ⟨c, _, _, a, ha, rfl⟩
    have hs := (A.mem_edges ..).mp ha
    refine ⟨Set.mem_univ _, Set.mem_univ _, Set.mem_univ _, hs, ?_, ih a⟩
    apply mem_box.mpr
    intro j
    have h₁ := mem_box.mp hs j
    have h₂ := mem_box.mp (A.span c a) j
    simp only [Size.extent, viewEntry, abs_le] at h₁ h₂ ⊢
    omega

end Atlas
end Rounding
