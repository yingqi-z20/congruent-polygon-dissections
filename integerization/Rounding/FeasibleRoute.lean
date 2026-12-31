module

public import Rounding.Basic

@[expose] public section

/-! A cut alternative for a single edge. The argument works on finite
edge sets even if the ambient vertex and edge types are infinite.
Each reachable endpoint stores a signed unit flow to that endpoint. -/

noncomputable section
namespace Rounding.Graph.Routing
open Finset
open scoped Classical

variable {V E : Type} (G : Graph V E) (s : Finset E) (e : E) (A B : E → Prop)

/-- A forward edge must satisfy A and a reversed edge must satisfy B. -/
def permitted (A B : E → Prop) (i : E) (z : ℝ) : Prop :=
  (z = 1 ∧ A i) ∨ (z = -1 ∧ B i)

/-- Every other endpoint touched by the flow has already been reached.
This permits extending reachability without ever repeating an edge. -/
inductive Reached (x : V) : V → Prop
  | intro (y : V) (c : E → ℝ)
      (hc : ∀ i, c i ≠ 0 → i ∈ s ∧ i ≠ e ∧ permitted A B i (c i))
      (hp : ∀ p : V → ℝ, ∑ i ∈ s, c i * (p (G.dst i) - p (G.src i)) = p y - p x)
      (prev : ∀ i, c i ≠ 0 → ∀ v, (v = G.src i ∨ v = G.dst i) → v ≠ y → Reached x v) :
      Reached x y

variable {G s e A B} {x y z : V}

theorem start : Reached G s e A B x x :=
  .intro x (fun _ => 0) (by simp) (by simp) (by simp)

private theorem add_single (G : Graph V E) (s : Finset E) (c : E → ℝ)
    (i : E) (hi : i ∈ s) (r : ℝ) (p : V → ℝ) :
    (∑ j ∈ s, (c j + (if j=i then r else 0)) * (p (G.dst j) - p (G.src j))) =
      (∑ j ∈ s, c j * (p (G.dst j) - p (G.src j))) + r * (p (G.dst i) - p (G.src i)) := by
  simp [add_mul,ite_mul,sum_add_distrib,hi]

theorem extend (hy : Reached G s e A B x y) (i : E) (hi : i ∈ s) (hne : i ≠ e)
    (r : ℝ) (hr : permitted A B i r)
    (hstep : (y = G.src i ∧ z = G.dst i ∧ r = 1) ∨ (y = G.dst i ∧ z = G.src i ∧ r = -1)) :
    Reached G s e A B x z := by
  have hold := hy
  obtain ⟨y,c,hc,hp,prev⟩ := hy
  by_cases he : z=y
  · exact he.symm ▸ hold
  by_cases hz : c i = 0
  · refine .intro z (fun j => c j + if j=i then r else 0) ?_ ?_ ?_
    · intro j hj
      by_cases hij : j=i
      · subst j
        exact ⟨hi,hne,by simpa [hz] using hr⟩
      simpa [hij] using hc j (by simpa [hij] using hj)
    · intro p
      rw [add_single _ _ _ _ hi,hp]
      rcases hstep with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;> ring
    · intro j hj v hv hvz
      by_cases hvy : v=y
      · exact hvy.symm ▸ hold
      by_cases hji : j=i
      · subst j
        rcases hstep with ⟨rfl,rfl,_⟩|⟨rfl,rfl,_⟩
        · exact (hv.elim hvy hvz).elim
        · exact (hv.elim hvz hvy).elim
      exact prev j (by simpa [hji] using hj) v hv hvy
  exact prev i hz z (hstep.elim (fun h => .inr h.2.1) (fun h => .inl h.2.1)) he

/-- Either there is a permitted unit circulation through e, or a 0/1
potential separating its endpoints and decreasing along every permitted
step in the remaining graph. -/
theorem cycle_or_cut (G : Graph V E) (s : Finset E) (e : E) (he : e ∈ s) (A B : E → Prop) :
    (∃ c : E → ℝ, G.Bal s c ∧ c e = 1 ∧ ∀ i ∈ s, i ≠ e → c i = 0 ∨ permitted A B i (c i)) ∨
    (∃ p : V → ℝ, (∀ v, p v = 0 ∨ p v = 1) ∧ p (G.src e) = 1 ∧ p (G.dst e) = 0 ∧
      ∀ i ∈ s, i ≠ e → (A i → p (G.dst i) ≤ p (G.src i)) ∧
        (B i → p (G.src i) ≤ p (G.dst i))) := by
  let R := Reached G s e A B (G.dst e)
  by_cases hs : R (G.src e)
  · obtain ⟨_,c,hc,hp,_⟩ := hs
    have hce : c e = 0 := by by_contra h; exact (hc e h).2.1 rfl
    left
    refine ⟨fun i => c i + if i=e then 1 else 0,?_,by simp [hce],?_⟩
    · intro p
      change (∑ i ∈ s, (c i + if i=e then 1 else 0) * (p (G.dst i) - p (G.src i))) = 0
      rw [add_single _ _ _ _ he,hp]
      ring
    · intro i _ h
      simp only [ite_eq_right h,add_zero]
      exact or_iff_not_imp_left.mpr (fun h' => (hc i h').2.2)
  right
  let p (v) : ℝ := if R v then 0 else 1
  have mono (a b : V) (h : R a → R b) : p b ≤ p a := by
    by_cases ha : R a
    · simp [p,ha,h ha]
    by_cases hb : R b <;> simp [p,ha,hb]
  refine ⟨p,fun v => by unfold p; split <;> simp,by simp [p,hs],?_,?_⟩
  · exact ite_eq_left start
  intro i hi hne
  constructor
  · intro ha
    exact mono _ _ (fun h => extend h i hi hne 1 (.inl ⟨rfl,ha⟩) (.inl ⟨rfl,rfl,rfl⟩))
  · intro hb
    exact mono _ _ (fun h => extend h i hi hne (-1) (.inr ⟨rfl,hb⟩) (.inr ⟨rfl,rfl,rfl⟩))

end Rounding.Graph.Routing
