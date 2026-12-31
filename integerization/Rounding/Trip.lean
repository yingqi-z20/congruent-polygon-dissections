module

public import Rounding.Circuit

@[expose] public section

/-! Lists of oriented edges support concatenation and reversal. Reversing
a list also reverses every traversal. Net counts change sign while total
charges and the set of traversed edges stay the same. -/

noncomputable section
namespace Rounding.Graph
open scoped Classical

variable {V E : Type} {G : Graph V E} {B d k : ℕ}
variable {x y z : V} {p q : List (E × Bool)}

def flipTrip (p : List (E × Bool)) : List (E × Bool) :=
  p.reverse.map (fun a => (a.1,!a.2))

theorem flipTrip_cons (e : E) (b : Bool) (p : List (E × Bool)) :
    flipTrip ((e,b)::p) = flipTrip p ++ [(e,!b)] := by simp [flipTrip]

@[simp] theorem length_flipTrip (p : List (E × Bool)) : (flipTrip p).length = p.length := by
  simp [flipTrip]

@[simp] theorem trace_flipTrip (p : List (E × Bool)) : traceSet (flipTrip p) = traceSet p := by
  simp [traceSet, flipTrip, Function.comp_def]

@[simp] theorem trace_append (p q : List (E × Bool)) :
    traceSet (p ++ q) = traceSet p ∪ traceSet q := by
  simp [traceSet]

private theorem flip_count (p : List (E × Bool)) (e : E) (b : Bool) :
    (flipTrip p).count (e,b) = p.count (e,!b) := by
  let f : E × Bool → E × Bool := fun a => (a.1,!a.2)
  have hf : Function.Injective f := by
    rintro ⟨x,b⟩ ⟨y,c⟩ h
    simpa [f] using h
  simpa [f, flipTrip] using List.count_map_of_injective p.reverse f hf (e,!b)

@[simp] theorem net_append (p q : List (E × Bool)) (e : E) :
    net (p ++ q) e = net p e + net q e := by
  simp only [net, List.count_append, Nat.cast_add]
  ring

@[simp] theorem net_flipTrip (p : List (E × Bool)) (e : E) :
    net (flipTrip p) e = -net p e := by
  simp [net, flip_count]

@[simp] theorem uses_append (p q : List (E × Bool)) (e : E) :
    uses (p ++ q) e = uses p e + uses q e := by
  simp only [uses, List.count_append]
  omega

@[simp] theorem uses_flipTrip (p : List (E × Bool)) (e : E) :
    uses (flipTrip p) e = uses p e := by
  simp [uses, flip_count, Nat.add_comm]

theorem uses_mem {e : E} (h : uses p e ≠ 0) : e ∈ traceSet p := by
  by_contra he
  have hn (b : Bool) : (e,b) ∉ p := fun hb =>
    he (List.mem_toFinset.mpr (List.mem_map_of_mem (f := Prod.fst) hb))
  exact h (by simp [uses, List.count_eq_zero_of_not_mem (hn true),
    List.count_eq_zero_of_not_mem (hn false)])

theorem uses_le_length (p : List (E × Bool)) (e : E) : uses p e ≤ p.length := by
  induction p with
  | nil => simp [uses]
  | cons a p ih =>
    obtain ⟨f,b⟩ := a
    unfold uses at *
    cases b <;> by_cases h : f = e <;> simp [h] <;> omega

theorem Trip.append (h : G.Trip x y p) (h' : G.Trip y z q) : G.Trip x z (p ++ q) := by
  induction h with
  | nil => exact h'
  | forward e _ ih => exact .forward e (ih h')
  | reverse e _ ih => exact .reverse e (ih h')

theorem Trip.flip (h : G.Trip x y p) : G.Trip y x (flipTrip p) := by
  induction h with
  | nil => exact .nil _
  | forward e _ ih =>
    rw [flipTrip_cons]
    exact ih.append (.reverse e (.nil _))
  | reverse e _ ih =>
    rw [flipTrip_cons]
    exact ih.append (.forward e (.nil _))

theorem Link.trip (h : G.Link x y k) : ∃ p, G.Trip x y p ∧ p.length ≤ k := by
  induction k generalizing x with
  | zero =>
    rw [Link] at h
    subst y
    exact ⟨[], .nil _, le_rfl⟩
  | succ k ih =>
    rw [Link] at h
    rcases h with rfl | ⟨e, (⟨rfl, h⟩ | ⟨rfl, h⟩)⟩
    · exact ⟨[], .nil _, Nat.zero_le _⟩
    · obtain ⟨p,hp,hl⟩ := ih h
      exact ⟨_, .forward e hp, Nat.succ_le_succ hl⟩
    · obtain ⟨p,hp,hl⟩ := ih h
      exact ⟨_, .reverse e hp, Nat.succ_le_succ hl⟩

private theorem Trip.reach (h : G.Trip x y p) (A : Atlas G d B)
    {v : V} (hv : v = y ∨ ∃ e ∈ traceSet p, G.src e = v) :
    A.ρ x v ≤ p.length := by
  have step {u w : V} {k : ℕ} (h₁ : A.ρ u w ≤ 1) (h₂ : A.ρ w v ≤ k) :
      A.ρ u v ≤ k+1 := by
    have ht := A.geom.tri u w v
    omega
  induction h with
  | nil x =>
    have he : v = x := by simpa [traceSet] using hv
    rw [he, A.geom.refl]
    exact le_rfl
  | forward e _ ih =>
    simp only [trace_cons, Finset.exists_mem_insert] at hv
    rcases hv with h | (rfl | h)
    · exact step (A.hop e) (ih (.inl h))
    · rw [A.geom.refl]
      exact Nat.zero_le _
    · exact step (A.hop e) (ih (.inr h))
  | reverse e _ ih =>
    have he : A.ρ (G.dst e) (G.src e) ≤ 1 := by rw [A.geom.symm]; exact A.hop e
    simp only [trace_cons, Finset.exists_mem_insert] at hv
    rcases hv with h | (rfl | h)
    · exact step he (ih (.inl h))
    · exact he.trans (Nat.succ_pos _)
    · exact step he (ih (.inr h))

theorem Trip.near (h : G.Trip x y p) (A : Atlas G d B) {e : E} (he : e ∈ traceSet p) :
    A.ρ x (G.src e) ≤ p.length :=
  h.reach A (.inr ⟨e,he,rfl⟩)

theorem Trip.dist (h : G.Trip x y p) (A : Atlas G d B) : A.ρ x y ≤ p.length :=
  h.reach A (.inl rfl)

end Rounding.Graph
