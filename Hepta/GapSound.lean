module
public import Hepta.GapRow
public import Hepta.GapProof

@[expose] public section
noncomputable section
namespace Hepta.Gap
open Complex
open scoped ComplexConjugate

open Real (pi)
open Q42

/-- The information about a putative tiling used by the angular search. -/
structure Board where
  v : Params
  lamp : Site → Prop
  chosen : Col → Prop
  initial : Satisfies v start
  avoid : ∀ p, banned p → ∀ k : ℤ, coord v p ≠ k
  zero : lamp origin
  follows : ∀ u, chosen u → ∀ i, i<3 → lamp (u.arm i)
  separate : ∀ u w, chosen u → chosen w → u.b=w.b → ∀ i j : ℕ,
    i<3 → j<3 → i≠j → u.arm i ≠ w.arm j
  split : ∀ p, lamp p → ∀ b, chosen (source p b 0) ∨ chosen (source p b 1) ∨ chosen (source p b 2)
  window : ∀ p, lamp p → ∀ k : ℤ, (low p k).ok v ∨ (high p k).ok v ∨ coord v p=k

namespace Board
variable (D : Board) {C : List Col} {H : List Row}

def Given (C : List Col) := ∀ u∈C, D.chosen u

theorem Given.add {D : Board} (h : D.Given C) {u} (hu : D.chosen u) : D.Given (u::C) :=
  List.forall_mem_cons.mpr ⟨hu,h⟩

theorem found (h : D.Given C) (r : ℕ) : D.lamp (refer C r) := by
  unfold refer
  split
  · exact D.zero
  cases he : C[(r-1)/3]? with
  | none => exact D.zero
  | some u => exact D.follows u (h _ (List.mem_of_getElem? he)) _ (by omega)

theorem collided (h : D.Given C) {r s t : ℕ} (he : clash C r s t) : False := by
  unfold clash at he
  split at he
  · rename_i u v hu hv
    simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,bne_iff_ne] at he
    rcases he with ⟨⟨⟨⟨hb,hs⟩,ht⟩,hn⟩,hh⟩
    exact D.separate u v (h _ (List.mem_of_getElem? hu)) (h _ (List.mem_of_getElem? hv))
      hb s t hs ht hn hh
  contradiction

theorem empty (t : Tree) (h : D.Given C) (a : Satisfies D.v H) (ht : t.check C H) : False := by
  induction t generalizing C H with
  | collide r s t => exact D.collided h ht
  | deny u => exact reject (combine a u) ht
  | ban p k m u n v =>
    simp only [Tree.check,Bool.and_eq_true,decide_eq_true_eq] at ht
    obtain ⟨⟨hb,hu⟩,hv⟩ := ht
    have hx := unweight (combine a u) hu
    have hy := unweight (combine a v) hv
    simp [on,off,Row.eval] at hx hy
    apply D.avoid p hb k
    unfold coord
    linarith
  | pick r b x y z ix iy iz =>
    simp only [Tree.check,Bool.and_eq_true] at ht
    rcases D.split _ (D.found h r) b with hw|hw|hw
    · exact ix (h.add hw) a ht.1.1
    · exact iy (h.add hw) a ht.1.2
    exact iz (h.add hw) a ht.2
  | cut r k x y z ix iy iz =>
    simp only [Tree.check,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at ht
    rcases D.window _ (D.found h r) k with hw|hw|hw
    · exact ix h (a.cons hw) ht.1.1
    · exact iy h (a.cons hw) ht.1.2
    rcases ht.2 with hb|hz
    · exact D.avoid _ hb k hw
    have ho : (on (refer C r) k).ok D.v ∧ (off (refer C r) k).ok D.v := by
      simp [Row.ok,Row.eval,on,off]
      unfold coord at hw
      constructor <;> linarith
    exact iz h ((a.cons ho.2).cons ho.1) hz

theorem blocked : ¬Nonempty Board := by
  rintro ⟨D⟩
  obtain ⟨t,h⟩ := sealed_tree
  exact D.empty t (by intro u he;cases he) D.initial h

end Board
end Hepta.Gap

