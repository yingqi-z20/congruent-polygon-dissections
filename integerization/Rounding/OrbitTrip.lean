module

public import Rounding.OrbitBasic
public import Rounding.Trip

@[expose] public section

/-! Project or lift a prescribed list of edges, retaining every direction,
repetition and parallel edge. Existence does not require freeness. -/

noncomputable section
namespace Rounding.Orbit
variable {V E H : Type} {G : Graph V E}

theorem trip_link {x y : V} {p : List (E × Bool)} (hp : G.Trip x y p) :
    G.Link x y p.length := by
  induction hp with
  | nil x => exact .refl _ _ _
  | forward e _ ih => exact .inr ⟨e,.inl ⟨rfl,ih⟩⟩
  | reverse e _ ih => exact .inr ⟨e,.inr ⟨rfl,ih⟩⟩

namespace Action
variable [Group H] [MulAction H V] [MulAction H E] (A : Action G H)

theorem projectTrip {x y : V} {p : List (E × Bool)} (h : G.Trip x y p) :
    A.graph.Trip (proj H x) (proj H y) (p.map fun a => (proj H a.1,a.2)) := by
  induction h with
  | nil x => exact .nil _
  | forward e _ ih => exact .forward (proj H e) ih
  | reverse e _ ih => exact .reverse (proj H e) ih

private theorem liftFrom {u y : Point H V} {p : List (Point H E × Bool)}
    (h : A.graph.Trip u y p) : ∀ x : V, proj H x = u →
    ∃ y' q, G.Trip x y' q ∧ proj H y' = y ∧ q.map (fun a => (proj H a.1,a.2)) = p := by
  induction h with
  | nil u =>
    intro x hx
    exact ⟨x,[],.nil _,hx,rfl⟩
  | forward a _ ih =>
    intro x hx
    obtain ⟨e,rfl,he⟩ := endpoint_surj A.src hx.symm
    obtain ⟨z,q,hq,hz,hm⟩ := ih (G.dst e) (by rw [← he]; rfl)
    exact ⟨z,_,.forward e hq,hz,by simp only [List.map_cons,he,hm]⟩
  | reverse a _ ih =>
    intro x hx
    obtain ⟨e,rfl,he⟩ := endpoint_surj A.dst hx.symm
    obtain ⟨z,q,hq,hz,hm⟩ := ih (G.src e) (by rw [← he]; rfl)
    exact ⟨z,_,.reverse e hq,hz,by simp only [List.map_cons,he,hm]⟩

theorem liftTrip {x : V} {y : Point H V} {p : List (Point H E × Bool)}
    (h : A.graph.Trip (proj H x) y p) :
    ∃ y' q, G.Trip x y' q ∧ proj H y' = y ∧ q.map (fun a => (proj H a.1,a.2)) = p :=
  A.liftFrom h x rfl

include A in
/-- The starting lift and the signed edge list determine the entire walk. -/
theorem uniqueTrip (hf : Free H V) {x y u v : V} {p q : List (E × Bool)}
    (h : G.Trip x y p) (h' : G.Trip u v q) (hx : x = u)
    (he : p.map (fun a => (proj H a.1,a.2)) = q.map (fun a => (proj H a.1,a.2))) :
    y = v ∧ p = q := by
  induction h generalizing u v q with
  | nil x =>
    cases h' with
    | nil => exact ⟨hx,rfl⟩
    | forward | reverse => simp at he
  | forward e _ ih =>
    cases h' with
    | nil | reverse => simp at he
    | forward e' hq =>
      simp only [List.map_cons,List.cons.injEq,Prod.mk.injEq,and_true] at he
      have h₀ : e = e' := (A.source hf (G.src e)).injOn rfl hx.symm he.1
      subst e'
      obtain ⟨hy,hp⟩ := ih hq rfl he.2
      exact ⟨hy,congrArg _ hp⟩
  | reverse e _ ih =>
    cases h' with
    | nil | forward => simp at he
    | reverse e' hq =>
      simp only [List.map_cons,List.cons.injEq,Prod.mk.injEq,and_true] at he
      have h₀ : e = e' := (A.target hf (G.dst e)).injOn rfl hx.symm he.1
      subst e'
      obtain ⟨hy,hp⟩ := ih hq rfl he.2
      exact ⟨hy,congrArg _ hp⟩

theorem projectLink {x y : V} {n : ℕ} (h : G.Link x y n) :
    A.graph.Link (proj H x) (proj H y) n := by
  obtain ⟨p,hp,hl⟩ := h.trip
  exact (trip_link (A.projectTrip hp)).mono (by simpa only [List.length_map] using hl)

theorem liftLink {x : V} {y : Point H V} {n : ℕ} (h : A.graph.Link (proj H x) y n) :
    ∃ y', G.Link x y' n ∧ proj H y' = y := by
  obtain ⟨p,hp,hl⟩ := h.trip
  obtain ⟨z,q,hq,hz,hm⟩ := A.liftTrip hp
  rw [← hm,List.length_map] at hl
  exact ⟨z,(trip_link hq).mono hl,hz⟩

theorem projectConnected {x y : V} (h : Connected G x y) :
    Connected A.graph (proj H x) (proj H y) := ⟨_,A.projectLink h.choose_spec⟩

theorem liftConnected {x : V} {y : Point H V} (h : Connected A.graph (proj H x) y) :
    ∃ z, Connected G x z ∧ proj H z = y := by
  obtain ⟨z,hz,he⟩ := A.liftLink h.choose_spec
  exact ⟨z,⟨_,hz⟩,he⟩

end Action
end Rounding.Orbit
