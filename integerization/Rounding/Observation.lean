module

public import Rounding.RawRead
public import Rounding.GridBound

/-! The uniform finite lookup theorem with a metric-free input. -/
@[expose] public section
noncomputable section
namespace Rounding
open Orbit
open scoped Classical
variable {V E : Type} {G : Graph V E} {d B C L : ℕ}

/-- The interface to one call of the local rule. The marked edge and
the finite graph with its labels are all the data available to the reader. -/
structure Observation (d B C : ℕ) where
  V : Type
  E : Type
  vertices : Finite V
  edges : Finite E
  raw : View.Raw V E d B C
  mark : E

namespace Observation
variable (q : Observation d B C)

def code (L : ℕ) (p : ℕ → Size) : Code d B C := q.raw.observe L p q.mark

def bit (L : ℕ) (p : ℕ → Size) (table : Finset (Code d B C)) : ℤ :=
  if q.code L p ∈ table then 1 else 0

/-- The enumeration of either finite carrier can be changed arbitrarily. -/
theorem code_eq (q' : Observation d B C) (hB : 1 ≤ B)
    (u : Iso q.raw.G q'.raw.G) (hm : u.edge q.mark = q'.mark)
    (ht : ∀ x, q.raw.t.temp x = q'.raw.t.temp (u.vertex x))
    (ha : ∀ e, q.raw.t.port e = q'.raw.t.port (u.edge e))
    (hf : ∀ e, q.raw.f e = q'.raw.f (u.edge e))
    (hπ : ∀ x y, q.raw.π x y = q'.raw.π (u.vertex x) (u.vertex y))
    (L : ℕ) (p : ℕ → Size) : q.code L p = q'.code L p := by
  let h : (q.raw.patch L).Iso (q'.raw.patch L) L := by
    refine ⟨u.vertex,u.edge,u.src,u.dst,ht,ha,fun e => congrArg Int.cast (hf e),hπ,?_⟩
    intro x y r hr
    have hd : r ≤ Cover.conflict B L := by
      rcases hr with rfl|rfl
      · exact Nat.le_mul_of_pos_left _ (by positivity)
      · exact le_rfl
    exact (Graph.cutDist_le hd).trans ((u.link_iff x y r).trans (Graph.cutDist_le hd).symm)
  unfold code View.Raw.observe
  rw [← hm]
  exact h.read_eq p _ q.mark

end Observation

namespace Coordinates
variable (X : Coordinates G d B)

def input (t : Labels V E B C) (L : ℕ) (f : E → ℤ) (e : E) : Observation d B C :=
  let r := G.src e
  let A := (X.charts r).atlas
  let x : Vert G r := ⟨r,.refl G r⟩
  let R := readRadius d B C L
  ⟨A.ball x R,A.induced x R,(A.ball_finite x R).to_subtype,(A.induced_finite x R).to_subtype,
    A.raw x (labels G t r) (fun a => f a.val) R,A.central C L (Cover.J B d) ⟨e,.refl G r⟩⟩

theorem input_code (t : Labels V E B C) (p : ℕ → Size)
    (hp : ∀ j < Cover.J B d, core B L + (p j).w ≤ outer B L) (f : E → ℤ) (e : E) :
    (X.input t L f e).code L p = X.observe t L p f e :=
  Atlas.raw_observe (X.charts (G.src e)).le_iff_link (labels G t (G.src e))
    (fun a => f a.val) L p hp ⟨e,.refl G _⟩

theorem input_output (t : Labels V E B C) (p : ℕ → Size)
    (hp : ∀ j < Cover.J B d, core B L + (p j).w ≤ outer B L)
    (table : Finset (Code d B C)) (f : E → ℤ) :
    (fun e => (X.input t L f e).bit L p table) = X.output t L p table f := by
  funext e
  rw [Observation.bit,output,X.input_code t p hp]

/-- Uniform bounds on both carriers and on every coordinate and edge
value read from the graph. The types of the two other labels are finite by definition. -/
theorem input_bounds (t : Labels V E B C) (L : ℕ) {f : E → ℤ}
    (hf : ∀ e, |f e| ≤ (B:ℤ)) (e : E) :
    let q := X.input t L f e
    let R := readRadius d B C L
    Nat.card q.V ≤ vol d (B*R)*B ∧ Nat.card q.E ≤ vol d (B*R)*B^2 ∧
    (∀ c v, q.raw.π c v ∈ box 0 (B*(R+R))) ∧ (∀ a, |q.raw.f a| ≤ (B:ℤ)) := by
  let r := G.src e
  let A := (X.charts r).atlas
  let x : Vert G r := ⟨r,.refl G r⟩
  let R := readRadius d B C L
  refine ⟨?_,?_,?_,fun a => hf a.val.val⟩
  · change Nat.card (A.ball x R) ≤ _
    rw [Nat.card_coe_set_eq,Set.ncard_eq_toFinset_card _ (A.ball_finite x R)]
    exact A.ball_card x R
  · change Nat.card (A.induced x R) ≤ _
    rw [Nat.card_coe_set_eq,Set.ncard_eq_toFinset_card _ (A.induced_finite x R)]
    exact A.induced_card x R
  · intro c v
    change A.π c.val v.val ∈ box 0 (B*(R+R))
    apply A.ball_box c.val
    exact (A.geom.tri _ x _).trans (Nat.add_le_add
      ((A.geom.symm _ _).le.trans c.property) v.property)

end Coordinates

/-- The labelled induced ball suffices. In particular distances are
reconstructed inside each ball and no fractional data need be supplied. -/
theorem lemma_E_local (d B k : ℕ) (M ε : ℝ) (hd : 2 ≤ d) (hB : 1 ≤ B) (hε : 0 < ε) :
    ∃ L : ℕ, ∃ p : ℕ → Size, B ≤ L ∧
      ∀ C : ℕ, ∃ table : Finset (Code d B C),
        ∀ {V E : Type} {G : Graph V E} (X : Coordinates G d B) (t : Labels V E B C),
          Coordinates.Proper G t L → ∀ (f : E → ℤ) (g : E → ℝ),
          (∀ e, |f e| ≤ (B:ℤ)) → Interior ε g →
          G.CircuitSum k M ((fun e => (f e:ℝ))-g) →
          let F := fun e => (X.input t L f e).bit L p table
          (∀ e, F e = 0 ∨ F e = 1) ∧ G.divergence F = G.divergence f := by
  obtain ⟨L,p,hL,hp,h⟩ := lemma_E_global d B k M ε hd hB hε
  refine ⟨L,p,hL,fun C => ?_⟩
  obtain ⟨table,htab⟩ := h C
  refine ⟨table,?_⟩
  intro V E G X t ht f g hf hg hz
  have he := X.input_output t p hp table f
  have ho := htab X t ht f g hf hg hz
  refine ⟨fun e => ?_,?_⟩
  · rw [he]
    exact ho.1 e
  · rw [he,Graph.divergence_eq X,Graph.divergence_eq X]
    exact ho.2

end Rounding
