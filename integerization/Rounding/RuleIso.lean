module

public import Rounding.OrbitBasic
public import Rounding.ViewIso
public import Rounding.ViewMatch

/-! The graph isomorphism transports both distances and all data read by
the rounding rule. Its outputs agree even without a feasibility hypothesis. -/

@[expose] public section
noncomputable section
namespace Rounding.Orbit.Iso
variable {V E V' E' : Type} {G : Graph V E} {G' : Graph V' E'} {d B C L : ℕ}
  {A : Atlas G d B} {A' : Atlas G' d B} {t : Labels V E B C} {t' : Labels V' E' B C}
  {f : E → ℝ} {f' : E' → ℝ} {p : ℕ → Size} (u : Iso G G')

theorem link_iff (x y : V) (k : ℕ) :
    G.Link x y k ↔ G'.Link (u.vertex x) (u.vertex y) k := by
  induction k generalizing x with
  | zero => rw [Graph.Link, Graph.Link, Equiv.apply_eq_iff_eq]
  | succ k ih =>
    rw [Graph.Link, Graph.Link]
    refine or_congr u.vertex.apply_eq_iff_eq.symm (u.edge.exists_congr ?_)
    intro e
    simp only [← u.src, ← u.dst, Equiv.apply_eq_iff_eq, ← ih]

/-- Forget the atlas witnesses while retaining the entire labelled graph. -/
private def raw (A : Atlas G d B) (t : Labels V E B C) (f : E → ℝ) : View.Patch V E d B C :=
  ⟨G, A.ρ, A.π, t, f⟩

private theorem view_read (A : Atlas G d B) (t : Labels V E B C) (f : E → ℝ)
    (L : ℕ) (p : ℕ → Size) (i : ℕ) :
    A.view t L p f i = (raw A t f).read L p i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Atlas.view, View.Patch.read, ih]
    simp only [Atlas.scene, Atlas.mem_edges, View.Patch.scene]
    rfl

theorem view_eq
    (ha : ∀ x y k, A.ρ x y ≤ k ↔ G.Link x y k)
    (ha' : ∀ x y k, A'.ρ x y ≤ k ↔ G'.Link x y k)
    (hπ : ∀ x y, A.π x y = A'.π (u.vertex x) (u.vertex y))
    (ht : ∀ x, t.temp x = t'.temp (u.vertex x))
    (hp : ∀ e, t.port e = t'.port (u.edge e))
    (hf : ∀ e, f e = f' (u.edge e))
    (L : ℕ) (p : ℕ → Size) (i : ℕ) (e : E) :
    A.view t L p f i e = A'.view t' L p f' i (u.edge e) := by
  let r : (raw A t f).Iso (raw A' t' f') L :=
    ⟨u.vertex, u.edge, u.src, u.dst, ht, hp, hf, hπ,
      fun x y k _ => (ha x y k).trans ((u.link_iff x y k).trans (ha' _ _ k).symm)⟩
  rw [view_read, view_read]
  exact r.read_eq p i e

theorem roundFlow_eq
    (ha : ∀ x y k, A.ρ x y ≤ k ↔ G.Link x y k)
    (ha' : ∀ x y k, A'.ρ x y ≤ k ↔ G'.Link x y k)
    (hπ : ∀ x y, A.π x y = A'.π (u.vertex x) (u.vertex y))
    (ht : ∀ x, t.temp x = t'.temp (u.vertex x))
    (hp : ∀ e, t.port e = t'.port (u.edge e))
    (hf : ∀ e, f e = f' (u.edge e))
    (h : A.Proper t L) (h' : A'.Proper t' L) (hL : B ≤ L)
    (hfit : ∀ j < Cover.J B d, core B L + (p j).w ≤ outer B L)
    (e : E) : A.roundFlow t L p f e = A'.roundFlow t' L p f' (u.edge e) :=
  Atlas.run_congr h h' hL hfit (u.view_eq ha ha' hπ ht hp hf L p (Cover.J B d) e)

end Rounding.Orbit.Iso
