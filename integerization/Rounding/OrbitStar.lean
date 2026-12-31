module

public import Rounding.OrbitBasic

@[expose] public section

/-! Combining the incoming and outgoing stars needs care when the two
endpoints of an edge might project to the same orbit. Disjointness of
distinct component translates suffices. So does a free action preserving
the two sides of a bipartite graph. -/

noncomputable section
namespace Rounding.Orbit
variable {V E H : Type} {G : Graph V E} [Group H] [MulAction H V] [MulAction H E]

theorem incident_connected {v : V} {e : E} (h : G.Incident v e) :
    Connected G v (G.src e) := by
  rcases h with rfl|rfl
  · exact .refl _ _
  · exact (Connected.edge G e).symm

namespace Action
variable (A : Action G H)

include A in
theorem incident (γ : H) (v : V) (e : E) (he : G.Incident v e) :
    G.Incident (γ • v) (γ • e) := by
  rcases he with h|h
  · exact Or.inl ((A.src γ e).trans (congrArg (γ • ·) h))
  · exact Or.inr ((A.dst γ e).trans (congrArg (γ • ·) h))

theorem starCover_of (h : ∀ γ : H, ∀ v e,
    G.Incident v e → G.Incident (γ • v) e → γ = 1) :
    G.StarCover A.graph (proj H) (proj H) := by
  intro v
  refine ⟨?_,?_,?_⟩
  · intro e he
    change G.Incident v e at he
    exact Or.imp (congrArg (proj H)) (congrArg (proj H)) he
  · intro e he e' he' heq
    obtain ⟨γ,rfl⟩ := (proj_eq H).mp heq
    have hg := h γ v (γ • e') he (A.incident γ v e' he')
    rw [hg,one_smul]
  · intro a ha
    change A.graph.Incident (proj H v) a at ha
    rcases ha with ha|ha
    · obtain ⟨e,he,hp⟩ := endpoint_surj A.src ha
      exact ⟨e,Or.inl he,hp⟩
    · obtain ⟨e,he,hp⟩ := endpoint_surj A.dst ha
      exact ⟨e,Or.inr he,hp⟩

theorem starCover (hs : Separated G H) : G.StarCover A.graph (proj H) (proj H) :=
  A.starCover_of fun γ v _ hv hw =>
    hs γ v ((incident_connected hv).trans (incident_connected hw).symm)

/-- A preserved bipartition descends to the actual vertex quotient. -/
def sideMap (H : Type) [Group H] [MulAction H V] (side : V → Bool)
    (hi : ∀ (γ : H) v, side (γ • v) = side v) : Point H V → Bool :=
  Quotient.lift side fun _ _ h => by
    obtain ⟨γ,rfl⟩ := (proj_eq H).mp (Quotient.sound h)
    exact hi γ _

@[simp] theorem sideMap_proj (side : V → Bool) (hi : ∀ (γ : H) v, side (γ • v) = side v)
    (v : V) : sideMap H side hi (proj H v) = side v := rfl

theorem bipartite {side : V → Bool} (hb : G.Bipartite side)
    (hi : ∀ (γ : H) v, side (γ • v) = side v) :
    A.graph.Bipartite (sideMap H side hi) := by
  intro a
  obtain ⟨e,rfl⟩ := Quotient.exists_rep a
  exact hb e

theorem starCover_bipartite (hf : Free H V) {side : V → Bool} (hb : G.Bipartite side)
    (hi : ∀ (γ : H) v, side (γ • v) = side v) : G.StarCover A.graph (proj H) (proj H) := by
  apply A.starCover_of
  intro γ v e h₁ h₂
  have he := hi γ v
  apply hf γ v
  rcases h₁ with h₁|h₁ <;> rcases h₂ with h₂|h₂
  · exact h₂.symm.trans h₁
  · rw [← h₂,← h₁,(hb e).1,(hb e).2] at he
    contradiction
  · rw [← h₂,← h₁,(hb e).1,(hb e).2] at he
    contradiction
  · exact h₂.symm.trans h₁

theorem liftPerfect (hs : Separated G H) {m : Point H E → Prop} (hm : A.graph.Perfect m) :
    G.Perfect (m ∘ proj H) := hm.lift (A.starCover hs)

theorem lift_equivariant (hs : Separated G H) {m : Point H E → Prop} (hm : A.graph.Perfect m)
    (γ : H) (v : V) :
    (A.liftPerfect hs hm).edge (γ • v) = γ • (A.liftPerfect hs hm).edge v :=
  hm.lift_equivariant (A.starCover hs) (fun g e => proj_smul g e) A.incident γ v

theorem liftPerfect_bipartite (hf : Free H V) {side : V → Bool} (hb : G.Bipartite side)
    (hi : ∀ (γ : H) v, side (γ • v) = side v) {m : Point H E → Prop}
    (hm : A.graph.Perfect m) : G.Perfect (m ∘ proj H) :=
  hm.lift (A.starCover_bipartite hf hb hi)

theorem lift_equivariant_bipartite (hf : Free H V) {side : V → Bool} (hb : G.Bipartite side)
    (hi : ∀ (γ : H) v, side (γ • v) = side v) {m : Point H E → Prop}
    (hm : A.graph.Perfect m) (γ : H) (v : V) :
    (A.liftPerfect_bipartite hf hb hi hm).edge (γ • v) =
      γ • (A.liftPerfect_bipartite hf hb hi hm).edge v :=
  hm.lift_equivariant (A.starCover_bipartite hf hb hi) (fun g e => proj_smul g e) A.incident γ v

end Action
end Rounding.Orbit
