module

public import Rounding.OrbitTrip
public import Rounding.OrbitStar

@[expose] public section

/-! A component that misses all its nonidentity translates projects
isomorphically onto the corresponding component of the orbit graph.
The local version needs no assumption away from this one component. -/

noncomputable section
namespace Rounding.Orbit
variable {V E H : Type} {G : Graph V E} [Group H] [MulAction H V]

def SeparatedAt (G : Graph V E) (H : Type) [Group H] [MulAction H V] (x : V) : Prop :=
  ∀ γ : H, γ ≠ 1 → Disjoint ((fun v => γ • v) '' {v | Connected G x v}) {v | Connected G x v}

theorem Separated.disjoint (hs : Separated G H) {γ : H} (hγ : γ ≠ 1) (x : V) :
    Disjoint ((fun v => γ • v) '' {v | Connected G x v}) {v | Connected G x v} := by
  rw [Set.disjoint_left]
  rintro _ ⟨v,hv,rfl⟩ hw
  exact hγ (hs γ v ((Connected.symm hv).trans hw))

theorem separated_iff : Separated G H ↔ ∀ x, SeparatedAt G H x := by
  refine ⟨fun hs x _ hγ => hs.disjoint hγ x,?_⟩
  intro h γ x hx
  by_contra hγ
  exact Set.disjoint_left.mp (h x γ hγ) ⟨x,Connected.refl G x,rfl⟩ hx

theorem SeparatedAt.trivial {x y : V} (hs : SeparatedAt G H x) {γ : H}
    (hy : Connected G x y) (hz : Connected G x (γ • y)) : γ = 1 := by
  by_contra hγ
  exact Set.disjoint_left.mp (hs γ hγ) ⟨y,hy,rfl⟩ hz

theorem SeparatedAt.same {x y z : V} (hs : SeparatedAt G H x)
    (hy : Connected G x y) (hz : Connected G x z) (he : proj H y = proj H z) : y = z := by
  obtain ⟨γ,rfl⟩ := (proj_eq H).mp he
  rw [hs.trivial hz hy,one_smul]

namespace Action
variable [MulAction H E] (A : Action G H)

include A in
theorem smulLink (γ : H) {x y : V} {n : ℕ} (h : G.Link x y n) :
    G.Link (γ • x) (γ • y) n := by
  induction n generalizing x with
  | zero =>
    rw [Graph.Link] at h ⊢
    rw [h]
  | succ n ih =>
    rw [Graph.Link] at h
    rcases h with rfl|⟨e,⟨rfl,h⟩|⟨rfl,h⟩⟩
    · exact .refl _ _ _
    · exact .inr ⟨γ • e,.inl ⟨A.src γ e,by rw [A.dst]; exact ih h⟩⟩
    · exact .inr ⟨γ • e,.inr ⟨A.dst γ e,by rw [A.src]; exact ih h⟩⟩

include A in
theorem smul_component (γ : H) (x : V) :
    (fun v => γ • v) '' {v | Connected G x v} = {v | Connected G (γ • x) v} := by
  ext y
  constructor
  · rintro ⟨v,⟨n,hv⟩,rfl⟩
    exact ⟨n,A.smulLink γ hv⟩
  · rintro ⟨n,hy⟩
    refine ⟨γ⁻¹ • y,⟨n,?_⟩,smul_inv_smul γ y⟩
    simpa only [inv_smul_smul] using A.smulLink γ⁻¹ hy

/-- Within one component, projected shortcuts lift back with no extra steps. -/
theorem link_iff_at {x y : V} (hs : SeparatedAt G H x) (hc : Connected G x y) (n : ℕ) :
    A.graph.Link (proj H x) (proj H y) n ↔ G.Link x y n := by
  refine ⟨fun h => ?_,A.projectLink⟩
  obtain ⟨z,hz,he⟩ := A.liftLink h
  rwa [hs.same ⟨n,hz⟩ hc he] at hz

theorem link_iff (hs : Separated G H) {x y : V} (hc : Connected G x y) (n : ℕ) :
    A.graph.Link (proj H x) (proj H y) n ↔ G.Link x y n :=
  A.link_iff_at (separated_iff.mp hs x) hc n

def vertexMap (x : V) (y : Vert G x) : Vert A.graph (proj H x) :=
  ⟨proj H y.val,A.projectConnected y.property⟩

def edgeMap (x : V) (e : Edge G x) : Edge A.graph (proj H x) :=
  ⟨proj H e.val,A.projectConnected e.property⟩

theorem vertex_bijective {v : V} (hs : SeparatedAt G H v) :
    Function.Bijective (A.vertexMap v) := by
  constructor
  · intro x y h
    exact Subtype.ext (hs.same x.property y.property (congrArg Subtype.val h))
  · intro w
    obtain ⟨z,hz,hz'⟩ := A.liftConnected w.property
    exact ⟨⟨z,hz⟩,Subtype.ext hz'⟩

theorem edge_bijective {v : V} (hs : SeparatedAt G H v) :
    Function.Bijective (A.edgeMap v) := by
  constructor
  · intro e e' h
    have he : proj H e.val = proj H e'.val := congrArg Subtype.val h
    obtain ⟨γ,hγ⟩ := (proj_eq H).mp he
    have hx : Connected G v (γ • G.src e'.val) := by
      rw [← A.src,hγ]
      exact e.property
    rw [hs.trivial e'.property hx,one_smul] at hγ
    exact Subtype.ext hγ.symm
  · intro a
    obtain ⟨z,hz,hz'⟩ := A.liftConnected a.property
    obtain ⟨e,he,hp⟩ := endpoint_surj A.src hz'.symm
    exact ⟨⟨e,by rwa [he]⟩,Subtype.ext hp⟩

def componentIsoAt {v : V} (hs : SeparatedAt G H v) :
    Iso (component G v) (component A.graph (proj H v)) where
  vertex := Equiv.ofBijective (A.vertexMap v) (A.vertex_bijective hs)
  edge := Equiv.ofBijective (A.edgeMap v) (A.edge_bijective hs)
  src _ := rfl
  dst _ := rfl

def componentIso (hs : Separated G H) (v : V) :
    Iso (component G v) (component A.graph (proj H v)) :=
  A.componentIsoAt (separated_iff.mp hs v)

@[simp] theorem componentIso_vertex (hs : Separated G H) (v : V) (x : Vert G v) :
    ((A.componentIso hs v).vertex x).val = proj H x.val := rfl

@[simp] theorem componentIso_edge (hs : Separated G H) (v : V) (e : Edge G v) :
    ((A.componentIso hs v).edge e).val = proj H e.val := rfl

end Action
end Rounding.Orbit
