module

public import Rounding.InitialLabels
public import Rounding.RuleIso
public import Rounding.Matching
public import Rounding.LemmaE

/-! Lemma E on the entire graph. Each edge is read from its own source.
Restriction to an arbitrary representative of the component commutes
with the local rule, including when the graph has infinitely many components. -/
@[expose] public section
noncomputable section
namespace Rounding
open Orbit
open scoped Classical
variable {V E : Type} {G : Graph V E} {d B C L k : ℕ} {p : ℕ → Size} {M ε : ℝ}

namespace Coordinates
variable (X : Coordinates G d B)

/-- Signed divergence in the original graph. A loop has net coefficient zero. -/
def div (f : E → ℤ) (v : V) : ℤ :=
  ∑ e ∈ X.star v, f e * ((if G.src e = v then 1 else 0) - (if G.dst e = v then 1 else 0))

theorem div_component (f : E → ℤ) {r : V} (v : Vert G r) :
    (X.charts r).atlas.zdiv (fun e => f e.val) v = X.div f v.val := by
  refine Finset.sum_bij (fun e _ => e.val) ?_ ?_ ?_ ?_
  · intro e he
    exact Finset.mem_subtype.mp he
  · exact fun _ _ _ _ he => Subtype.ext he
  · intro a ha
    have hs : Connected G r (G.src a) := by
      rcases (X.mem_star _ _).mp ha with he|he
      · rw [he]
        exact v.property
      · exact (show Connected G r (G.dst a) by rw [he]; exact v.property).trans
          (Connected.edge G a).symm
    exact ⟨⟨a,hs⟩,Finset.mem_subtype.mpr ha,rfl⟩
  · intro e _
    simp only [Subtype.ext_iff]
    rfl

/-- Observe only the induced finite patch about the original source. -/
def observe (t : Labels V E B C) (L : ℕ) (p : ℕ → Size) (f : E → ℤ) (e : E) : Code d B C :=
  (X.charts (G.src e)).atlas.inspect (labels G t (G.src e)) L p (fun a => (f a.val:ℝ))
    ⟨e,.refl G _⟩

def output (t : Labels V E B C) (L : ℕ) (p : ℕ → Size) (table : Finset (Code d B C))
    (f : E → ℤ) (e : E) : ℤ :=
  if X.observe t L p f e ∈ table then 1 else 0

theorem observe_component (t : Labels V E B C)
    (hp : ∀ i < Cover.J B d, core B L + (p i).w ≤ outer B L)
    (f : E → ℤ) {r : V} (e : Edge G r) :
    X.observe t L p f e.val =
      (X.charts r).atlas.inspect (labels G t r) L p (fun a => (f a.val:ℝ)) e := by
  let u := rebaseIso e.property
  have hv := u.view_eq (t := labels G t r) (t' := labels G t (G.src e.val))
    (f := fun a => (f a.val:ℝ)) (f' := fun a => (f a.val:ℝ))
    (X.charts r).le_iff_link (X.charts (G.src e.val)).le_iff_link
    (fun _ _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) L p (Cover.J B d) e
  rw [Atlas.view_local _ _ hp,Atlas.view_local _ _ hp] at hv
  exact hv.symm

theorem output_component (t : Labels V E B C)
    (hp : ∀ i < Cover.J B d, core B L + (p i).w ≤ outer B L)
    (table : Finset (Code d B C)) (f : E → ℤ) (r : V) :
    (fun e : Edge G r => (X.output t L p table f e.val:ℝ)) =
      (X.charts r).atlas.fromTable (labels G t r) L p table (fun a => (f a.val:ℝ)) := by
  funext e
  simp only [output,X.observe_component t hp f e,Int.cast_ite,Int.cast_one,Int.cast_zero,
    Atlas.fromTable]

theorem output_correct (plan : Plan d B (max (B*k) (newRadius B d)) M ε L p)
    {t : Labels V E B C} (ht : Proper G t L) {f : E → ℤ} {g : E → ℝ}
    (hf : ∀ e, |f e| ≤ (B:ℤ)) (hg : Interior ε g)
    (hz : G.CircuitSum k M ((fun e => (f e:ℝ))-g)) :
    let F := X.output t L p (lookup d B C L p) f
    (∀ e, F e = 0 ∨ F e = 1) ∧ X.div F = X.div f := by
  let F := X.output t L p (lookup d B C L p) f
  refine ⟨?_,?_⟩
  · intro e
    simp only [output]
    split <;> simp
  · funext r
    let v : Vert G r := ⟨r,.refl G r⟩
    have hb := Bounded.of_int (B := B) (f := fun a : Edge G r => f a.val) (fun a => hf a.val)
    have hr := Atlas.roundFlow_correct (g := fun a => g a.val) plan (X.proper ht r) hb
      (fun a => hg a.val) (hz.component r)
    have hF : (X.charts r).atlas.Rounded (fun a => (f a.val:ℝ)) (fun a => (F a.val:ℝ)) := by
      unfold F
      rw [X.output_component t plan.fits,Atlas.lookup_eq plan (X.proper ht r) hb hr]
      exact hr
    exact (X.div_component F v).symm.trans
      ((congrFun hF.zdiv_eq v).trans (X.div_component f v))

end Coordinates

/-- A single finite rule for all components, without an assumed distance,
an enumeration of the graph, or a selection of roots in the input. -/
theorem lemma_E_global (d B k : ℕ) (M ε : ℝ) (hd : 2 ≤ d) (hB : 1 ≤ B) (hε : 0 < ε) :
    ∃ L : ℕ, ∃ p : ℕ → Size, B ≤ L ∧
      (∀ i < Cover.J B d, core B L + (p i).w ≤ outer B L) ∧
      ∀ C : ℕ, ∃ table : Finset (Code d B C),
        ∀ {V E : Type} {G : Graph V E} (X : Coordinates G d B) (t : Labels V E B C),
          Coordinates.Proper G t L → ∀ (f : E → ℤ) (g : E → ℝ),
          (∀ e, |f e| ≤ (B:ℤ)) → Interior ε g →
          G.CircuitSum k M ((fun e => (f e:ℝ))-g) →
          let F := X.output t L p table f
          (∀ e, F e = 0 ∨ F e = 1) ∧ X.div F = X.div f := by
  obtain ⟨L,p,h⟩ := plan_exists hd hB M hε (le_max_right (B*k) (newRadius B d))
  refine ⟨L,p,h.large,h.fits,fun C => ⟨lookup d B C L p,?_⟩⟩
  intro V E G X t ht f g hf hg hz
  exact X.output_correct h ht hf hg hz

/-- No labels need be supplied for pure existence. -/
theorem Coordinates.exists_binary (X : Coordinates G d B) (hd : 2 ≤ d) (hε : 0 < ε)
    {f : E → ℤ} {g : E → ℝ} (hf : ∀ e, |f e| ≤ (B:ℤ)) (hg : Interior ε g)
    (hz : G.CircuitSum k M ((fun e => (f e:ℝ))-g)) :
    ∃ F : E → ℤ, (∀ e, F e = 0 ∨ F e = 1) ∧ X.div F = X.div f := by
  obtain ⟨L,p,h⟩ := plan_exists hd X.pos M hε (le_max_right (B*k) (newRadius B d))
  obtain ⟨t,ht⟩ := X.exists_labels L
  exact ⟨_,X.output_correct h ht hf hg hz⟩

end Rounding
