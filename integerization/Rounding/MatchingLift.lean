module

public import Rounding.Basic

@[expose] public section

/-! Matching on a multigraph and lifting through a local bijection.
The graph upstairs needs no atlas. Equivariance only uses invariance of
the edge projection and preservation of incidence, with no freeness
hypothesis on vertices or edges. -/

noncomputable section
namespace Rounding
open scoped Classical
variable {V E V' E' Γ : Type} {G : Graph V E} {G' : Graph V' E'}

def Graph.Bipartite (G : Graph V E) (side : V → Bool) : Prop :=
  ∀ e, side (G.src e) = true ∧ side (G.dst e) = false
def Graph.Incident (G : Graph V E) (v : V) (e : E) : Prop :=
  G.src e = v ∨ G.dst e = v
def Graph.Perfect (G : Graph V E) (m : E → Prop) : Prop :=
  ∀ v, ∃! e, G.Incident v e ∧ m e
def Graph.StarCover (G' : Graph V' E') (G : Graph V E) (p : V' → V) (r : E' → E) : Prop :=
  ∀ v, Set.BijOn r {e | G'.Incident v e} {e | G.Incident (p v) e}

namespace Graph.Perfect
variable {p : V' → V} {r : E' → E} {m : E → Prop}

theorem lift (hm : G.Perfect m) (h : G'.StarCover G p r) : G'.Perfect (m ∘ r) := by
  intro v
  obtain ⟨e,⟨he,hm'⟩,hu⟩ := hm (p v)
  obtain ⟨e',he',hr⟩ := (h v).surjOn he
  refine ⟨e',⟨he',show m (r e') by rw [hr]; exact hm'⟩,?_⟩
  rintro a ⟨ha,hma⟩
  apply (h v).injOn ha he'
  exact (hu _ ⟨(h v).mapsTo ha,hma⟩).trans hr.symm

theorem lift_invariant [Group Γ] [MulAction Γ E'] (hm : G.Perfect m)
    (h : G'.StarCover G p r) (hp : ∀ γ : Γ, ∀ e, r (γ • e) = r e) :
    G'.Perfect (m ∘ r) ∧ ∀ γ : Γ, ∀ e, m (r (γ • e)) ↔ m (r e) :=
  ⟨hm.lift h,fun γ e => by rw [hp]⟩

def edge (hm : G.Perfect m) (v : V) : E := (hm v).exists.choose

theorem edge_spec (hm : G.Perfect m) (v : V) :
    G.Incident v (hm.edge v) ∧ m (hm.edge v) := (hm v).exists.choose_spec

theorem lift_edge (hm : G.Perfect m) (h : G'.StarCover G p r) (v : V') :
    r ((hm.lift h).edge v) = hm.edge (p v) := by
  have he := (hm.lift h).edge_spec v
  exact (hm (p v)).unique ⟨(h v).mapsTo he.1,he.2⟩ (hm.edge_spec _)

theorem edge_equivariant [Group Γ] [MulAction Γ V] [MulAction Γ E] (hm : G.Perfect m)
    (ha : ∀ γ : Γ, ∀ v e, G.Incident v e → G.Incident (γ • v) (γ • e))
    (hi : ∀ γ : Γ, ∀ e, m (γ • e) ↔ m e) (γ : Γ) (v : V) :
    hm.edge (γ • v) = γ • hm.edge v := by
  have he := hm.edge_spec v
  exact (hm (γ • v)).unique (hm.edge_spec _) ⟨ha _ _ _ he.1,(hi _ _).mpr he.2⟩

theorem lift_equivariant [Group Γ] [MulAction Γ V'] [MulAction Γ E'] (hm : G.Perfect m)
    (h : G'.StarCover G p r) (hp : ∀ γ : Γ, ∀ e, r (γ • e) = r e)
    (ha : ∀ γ : Γ, ∀ v e, G'.Incident v e → G'.Incident (γ • v) (γ • e))
    (γ : Γ) (v : V') :
    (hm.lift h).edge (γ • v) = γ • (hm.lift h).edge v :=
  (hm.lift h).edge_equivariant ha (hm.lift_invariant h hp).2 γ v

end Graph.Perfect
end Rounding
