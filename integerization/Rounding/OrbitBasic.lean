module

public import Rounding.MatchingLift
public import Rounding.MetricLink
public import Mathlib.GroupTheory.GroupAction.Defs

@[expose] public section

/-! The actual orbit multigraph for lemma D of `families/整格坐标.md`.
Vertex orbits and edge orbits are taken separately. No identification
of parallel edges other than the given action is made. -/

noncomputable section
namespace Rounding.Orbit
variable {V E W F H : Type} {G : Graph V E}

abbrev Point (H V : Type) [Group H] [MulAction H V] := Quotient (MulAction.orbitRel H V)
def proj (H : Type) [Group H] [MulAction H V] (x : V) : Point H V := Quotient.mk _ x

structure Action (G : Graph V E) (H : Type) [Group H] [MulAction H V] [MulAction H E] : Prop where
  src : ∀ γ : H, ∀ e, G.src (γ • e) = γ • G.src e
  dst : ∀ γ : H, ∀ e, G.dst (γ • e) = γ • G.dst e

def Free (H V : Type) [Group H] [MulAction H V] := ∀ (γ : H) (v : V), γ • v = v → γ = 1
def Connected (G : Graph V E) (x y : V) := ∃ n, G.Link x y n
def Separated (G : Graph V E) (H : Type) [Group H] [MulAction H V] :=
  ∀ (γ : H) (v : V), Connected G v (γ • v) → γ = 1

theorem Connected.refl (G : Graph V E) (x : V) : Connected G x x := ⟨0,.refl G _ _⟩
theorem Connected.symm {x y : V} (h : Connected G x y) : Connected G y x :=
  ⟨_,h.choose_spec.symm⟩
theorem Connected.trans {x y z : V} (h : Connected G x y) (k : Connected G y z) :
    Connected G x z := ⟨_,h.choose_spec.trans k.choose_spec⟩
theorem Connected.edge (G : Graph V E) (e : E) : Connected G (G.src e) (G.dst e) := ⟨1,.edge e⟩

abbrev Vert (G : Graph V E) (x : V) := {v : V // Connected G x v}
abbrev Edge (G : Graph V E) (x : V) := {e : E // Connected G x (G.src e)}
def component (G : Graph V E) (x : V) : Graph (Vert G x) (Edge G x) where
  src e := ⟨G.src e.val,e.property⟩
  dst e := ⟨G.dst e.val,e.property.trans (.edge G e.val)⟩

structure Iso (G : Graph V E) (G' : Graph W F) where
  vertex : V ≃ W
  edge : E ≃ F
  src : ∀ e, vertex (G.src e) = G'.src (edge e)
  dst : ∀ e, vertex (G.dst e) = G'.dst (edge e)

variable [Group H] [MulAction H V]

theorem proj_eq (H : Type) [Group H] [MulAction H V] {v w : V} :
    proj H v = proj H w ↔ ∃ γ : H, γ • w = v :=
  Quotient.eq.trans (MulAction.orbitRel_apply.trans MulAction.mem_orbit_iff)

@[simp] theorem proj_smul (γ : H) (v : V) : proj H (γ • v) = proj H v :=
  (proj_eq H).mpr ⟨γ,rfl⟩

theorem Separated.free (hs : Separated G H) : Free H V :=
  fun γ v h => hs γ v (by rw [h]; exact .refl G v)

theorem Separated.same (hs : Separated G H) {x y : V}
    (hc : Connected G x y) (he : proj H x = proj H y) : x = y := by
  obtain ⟨γ,rfl⟩ := (proj_eq H).mp he
  rw [hs γ y hc.symm,one_smul]

variable [MulAction H E]

def quotMap (H : Type) [Group H] [MulAction H V] [MulAction H E]
    (f : E → V) (hf : ∀ γ : H, ∀ e, f (γ • e) = γ • f e) :
    Point H E → Point H V :=
  Quotient.lift (fun e => proj H (f e)) fun e e' h => by
    obtain ⟨γ,rfl⟩ := (proj_eq H).mp (Quotient.sound h)
    rw [hf,proj_smul]

theorem endpoint_surj {f : E → V} (hf : ∀ γ : H, ∀ e, f (γ • e) = γ • f e)
    {v : V} {a : Point H E} (h : quotMap H f hf a = proj H v) :
    ∃ e, f e = v ∧ proj H e = a := by
  obtain ⟨e,rfl⟩ := Quotient.exists_rep a
  obtain ⟨γ,hγ⟩ := (proj_eq H).mp (show proj H v = proj H (f e) from h.symm)
  exact ⟨γ • e,(hf γ e).trans hγ,proj_smul γ e⟩

theorem endpoint {f : E → V} (hf : ∀ γ : H, ∀ e, f (γ • e) = γ • f e)
    (hfree : Free H V) (v : V) :
    Set.BijOn (proj H) {e : E | f e = v} {e | quotMap H f hf e = proj H v} := by
  refine ⟨fun _ h => congrArg (proj H) (show f _ = v from h),?_,
    fun _ ha => endpoint_surj hf ha⟩
  intro e he e' he' heq
  obtain ⟨γ,rfl⟩ := (proj_eq H).mp heq
  change f (γ • e') = v at he
  change f e' = v at he'
  rw [hf,he'] at he
  rw [hfree γ v he,one_smul]

namespace Action

def graph (A : Action G H) : Graph (Point H V) (Point H E) where
  src := quotMap H G.src A.src
  dst := quotMap H G.dst A.dst

variable (A : Action G H)

@[simp] theorem src_proj (e : E) : A.graph.src (proj H e) = proj H (G.src e) := rfl
@[simp] theorem dst_proj (e : E) : A.graph.dst (proj H e) = proj H (G.dst e) := rfl

theorem source (hf : Free H V) (v : V) :
    Set.BijOn (proj H) {e : E | G.src e = v} {e | A.graph.src e = proj H v} :=
  endpoint A.src hf v

theorem target (hf : Free H V) (v : V) :
    Set.BijOn (proj H) {e : E | G.dst e = v} {e | A.graph.dst e = proj H v} :=
  endpoint A.dst hf v

end Action
end Rounding.Orbit
