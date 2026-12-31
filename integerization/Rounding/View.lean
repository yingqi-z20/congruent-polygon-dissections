module

public import Rounding.ViewDecode
public import Rounding.ViewIso
public import Rounding.Window

@[expose] public section

/-! Finite locality of the rounding rule.
The same radius, alphabet, and output table work on all graphs with the
fixed parameters. A finite test family determining the raw neighbourhood
up to isomorphism suffices to decide the selected edges. -/

noncomputable section
namespace Rounding
open scoped Classical

namespace Atlas
variable {V E V' E' : Type} {G : Graph V E} {G' : Graph V' E'} {d B C L i : ℕ}
  {A : Atlas G d B} {A' : Atlas G' d B} {t : Labels V E B C} {t' : Labels V' E' B C}
  {e : E} {e' : E'} {f : E → ℝ} {f' : E' → ℝ} {p : ℕ → Size}

theorem ball_card (A : Atlas G d B) (x : V) (R : ℕ) :
    (A.ball_finite x R).toFinset.card ≤ vol d (B*R) * B := by
  refine (Finset.card_le_card ?_).trans (A.verts_card x (B*R))
  intro a ha
  exact (A.mem_verts ..).mpr (A.ball_box x ((A.ball_finite x R).mem_toFinset.mp ha))

theorem induced_card (A : Atlas G d B) (x : V) (R : ℕ) :
    (A.induced_finite x R).toFinset.card ≤ vol d (B*R) * B^2 := by
  refine (Finset.card_le_card ?_).trans (A.edges_card x (B*R))
  intro a ha
  exact (A.mem_edges ..).mpr (A.ball_box x ((A.induced_finite x R).mem_toFinset.mp ha).1)

theorem run_local (h : A.Proper t L) (h' : A'.Proper t' L) (hL : B ≤ L)
    (hp : ∀ j < i, core B L + (p j).w ≤ outer B L)
    (u : (A.patch (G.src e) t f (View.radius B C L i)).Iso
      (A'.patch (G'.src e') t' f' (View.radius B C L i)) L)
    (hu : u.edge (A.central C L i e) = A'.central C L i e') :
    A.run t L p f i e = A'.run t' L p f' i e' := by
  apply run_congr h h' hL hp
  rw [A.view_local t hp f e, A'.view_local t' hp f' e', u.read_eq, hu]

/-- A single finite set of accepting views classifies every final edge
by evaluating only its induced neighbourhood. -/
theorem local_accept_iff (h : A.Proper t L) (hL : B ≤ L)
    (hp : ∀ j < Cover.J B d, core B L + (p j).w ≤ outer B L)
    (hf : ∀ a, ∃ z : ℤ, f a = z) (hb : ∀ a, |f a| ≤ (B : ℝ)) (a : E) :
    (A.patch (G.src a) t f (View.radius B C L (Cover.J B d))).read L p (Cover.J B d)
      (A.central C L (Cover.J B d) a) ∈ View.accept d B C L p ↔
        A.roundFlow t L p f a = 1 := by
  rw [← A.view_local t hp f a]
  exact accept_iff h hL hp hf hb a

end Atlas

namespace View

/-- A pointed input. Parameter families may use different components and
different vertex or edge types at different points. -/
structure Query (d B C : ℕ) where
  V : Type
  E : Type
  G : Graph V E
  A : Atlas G d B
  t : Labels V E B C
  f : E → ℝ
  e : E

namespace Query
variable {d B C L : ℕ} {p : ℕ → Size}

/-- Agreement of finite raw data up to a renaming of vertices and edges. -/
def Matches (q q' : Query d B C) (L : ℕ) : Prop :=
  let i := Cover.J B d
  ∃ u : (q.A.patch (q.G.src q.e) q.t q.f (radius B C L i)).Iso
    (q'.A.patch (q'.G.src q'.e) q'.t q'.f (radius B C L i)) L,
    u.edge (q.A.central C L i q.e) = q'.A.central C L i q'.e

def output (q : Query d B C) (L : ℕ) (p : ℕ → Size) : ℝ :=
  q.A.roundFlow q.t L p q.f q.e

theorem output_eq {q q' : Query d B C} (h : q.A.Proper q.t L) (h' : q'.A.Proper q'.t L)
    (hL : B ≤ L) (hp : ∀ j < Cover.J B d, core B L + (p j).w ≤ outer B L)
    (hm : q.Matches q' L) : q.output L p = q'.output L p := by
  obtain ⟨u, hu⟩ := hm
  exact Atlas.run_local h h' hL hp u hu

/-- If finitely many comparisons already determine the labelled patches,
acceptance is a finite disjunction of conjunctions of the same comparisons
and their negations. This applies in particular to affine comparisons. -/
theorem finite_tests {X I : Type} [Finite I] (q : X → Query d B C) (test : I → X → Prop)
    (h : ∀ x, (q x).A.Proper (q x).t L) (hL : B ≤ L)
    (hp : ∀ j < Cover.J B d, core B L + (p j).w ≤ outer B L)
    (hm : ∀ x y, (∀ j, test j x ↔ test j y) → (q x).Matches (q y) L) :
    ∃ patterns : Finset (Set I), ∀ x, (q x).output L p = 1 ↔
      ∃ U ∈ patterns, (∀ j ∈ U, test j x) ∧ (∀ j ∉ U, ¬ test j x) := by
  let S : Set (Set I) := {U | ∃ y, (q y).output L p = 1 ∧ U = {j | test j y}}
  have hs : S.Finite := Set.finite_univ.powerset.subset (fun _ _ => Set.subset_univ _)
  refine ⟨hs.toFinset, fun x => ⟨?_, ?_⟩⟩
  · intro hx
    exact ⟨{j | test j x}, hs.mem_toFinset.mpr ⟨x, hx, rfl⟩, fun _ hj => hj, fun _ hj => hj⟩
  · rintro ⟨U, hU, ht, hn⟩
    obtain ⟨y, hy, rfl⟩ := hs.mem_toFinset.mp hU
    refine (output_eq (h x) (h y) hL hp (hm x y ?_)).trans hy
    exact fun j => ⟨fun hj => by_contra fun hneg => hn j hneg hj, ht j⟩

end Query
end View
end Rounding
