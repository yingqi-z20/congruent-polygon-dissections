module

public import Rounding.OrbitBasic
public import Rounding.Circuit

@[expose] public section

/-! Restrict a family of closed walks to one connected component. Each
walk outside the component becomes an empty walk at the chosen root. The
two directional counts on every retained edge remain unchanged. -/

noncomputable section
namespace Rounding.Graph
open scoped Classical
open Orbit

variable {V E : Type} {G : Graph V E}

private def restrictVertex (G : Graph V E) (r x : V) : Vert G r :=
  if h : Connected G r x then ⟨x,h⟩ else ⟨r,.refl G r⟩

private def restrictStep (G : Graph V E) (r : V) (a : E × Bool) : Option (Edge G r × Bool) :=
  if h : Connected G r (G.src a.1) then some (⟨a.1,h⟩,a.2) else none

private theorem restrictTrip (r : V) {x y : V} {p : List (E × Bool)} (h : G.Trip x y p) :
    (component G r).Trip (restrictVertex G r x) (restrictVertex G r y)
      (p.filterMap (restrictStep G r)) := by
  induction h with
  | nil => exact .nil _
  | forward e _ ih =>
    by_cases he : Connected G r (G.src e)
    · have hd := he.trans (Connected.edge G e)
      simp only [restrictVertex, List.filterMap_cons, restrictStep, dite_eq_left he,
        dite_eq_left hd] at ih ⊢
      exact Trip.forward (G := component G r) ⟨e,he⟩ ih
    · have hd : ¬Connected G r (G.dst e) := fun h => he (h.trans (Connected.edge G e).symm)
      simp only [restrictVertex, List.filterMap_cons, restrictStep, dite_eq_right he,
        dite_eq_right hd] at ih ⊢
      exact ih
  | reverse e _ ih =>
    by_cases he : Connected G r (G.src e)
    · have hd := he.trans (Connected.edge G e)
      simp only [restrictVertex, List.filterMap_cons, restrictStep, dite_eq_left he,
        dite_eq_left hd] at ih ⊢
      exact Trip.reverse (G := component G r) ⟨e,he⟩ ih
    · have hd : ¬Connected G r (G.dst e) := fun h => he (h.trans (Connected.edge G e).symm)
      simp only [restrictVertex, List.filterMap_cons, restrictStep, dite_eq_right he,
        dite_eq_right hd] at ih ⊢
      exact ih

private theorem restrictCount {r : V} [BEq (Edge G r)] [LawfulBEq (Edge G r)]
    (e : Edge G r) (b : Bool) (p : List (E × Bool)) :
    (p.filterMap (restrictStep G r)).count (e,b) = p.count (e.val,b) := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    obtain ⟨f,c⟩ := a
    by_cases hf : Connected G r (G.src f)
    · have he : (⟨f,hf⟩ : Edge G r) = e ↔ f = e.val := Subtype.ext_iff
      simp only [List.filterMap_cons, restrictStep, dite_eq_left hf, List.count_cons,
        beq_iff_eq, Prod.mk.injEq, he, ih]
    · have hn : f ≠ e.val := by
        intro h
        exact hf (h ▸ e.property)
      have hne : (f,c) ≠ (e.val,b) := fun hh => hn (congrArg Prod.fst hh)
      simp only [List.filterMap_cons, restrictStep, dite_eq_right hf, List.count_cons_of_ne hne, ih]

theorem CircuitSum.component {k : ℕ} {M : ℝ} {z : E → ℝ} (h : G.CircuitSum k M z) (r : V) :
    (Orbit.component G r).CircuitSum k M (fun e => z e.val) := by
  obtain ⟨ι,p,a,hp,hz,hm⟩ := h
  refine ⟨ι,fun i => (p i).filterMap (restrictStep G r),a,?_,?_,?_⟩
  · intro i
    obtain ⟨⟨x,hx⟩,hl⟩ := hp i
    exact ⟨⟨_,restrictTrip r hx⟩,(List.length_filterMap_le _ _).trans hl⟩
  · intro e
    simpa only [net, restrictCount] using hz e.val
  · intro e
    simpa only [uses, restrictCount] using hm e.val

end Rounding.Graph
