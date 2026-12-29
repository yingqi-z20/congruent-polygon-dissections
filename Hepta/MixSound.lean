module
public import Hepta.GapRow
public import Hepta.MixData

@[expose] public section
noncomputable section
namespace Hepta.Mix.Play
open Complex
open scoped ComplexConjugate

open Real (pi)
open Q42 Gap


structure Board (D : Scene) where
  v : Params
  lamp : Bool → Site → Prop
  chosen : Bool → Col → Prop
  initial : Satisfies v D.base
  avoid : ∀ p, forbidden D p → ∀ k : ℤ, coord v p ≠ k
  zero : ∀ n, lamp n origin
  follows : ∀ n u, chosen n u → ∀ i, i<3 → lamp n (u.arm i)
  separate : ∀ n u w, chosen n u → chosen n w → ∀ i j : ℕ,
    i<3 → j<3 → i≠j → tag u i=tag w j → u.arm i ≠ w.arm j
  split : ∀ n p, lamp n p → ∀ b, chosen n (supply p b 0) ∨ chosen n (supply p b 1) ∨ chosen n (supply p b 2)
  window : ∀ n p, lamp n p → ∀ k : ℤ, (lower (D.win n) p k).ok v ∨ (upper (D.win n) p k).ok v ∨
    ((D.win n).B≠0 ∧ (D.win n).F≠0 ∧ coord v p=k)

namespace Board
variable {S : Scene} (D : Board S) {C : List Piece} {H : List Row}

def Given (C : List Piece) := ∀ u∈C, D.chosen u.n u.u

theorem Given.add {D : Board S} (h : D.Given C) {u : Piece} (hu : D.chosen u.n u.u) : D.Given (u::C) :=
  List.forall_mem_cons.mpr ⟨hu,h⟩

theorem found (h : D.Given C) (n : Bool) (r : ℕ) :
    D.lamp (locate C n r).1 (locate C n r).2 := by
  unfold locate
  split
  · exact D.zero _
  cases he : C[(r-1)/3]? with
  | none => exact D.zero _
  | some u => exact D.follows _ _ (h _ (List.mem_of_getElem? he)) _ (by omega)

theorem collided (h : D.Given C) {r s t : ℕ} (he : collide C r s t) : False := by
  unfold collide at he
  split at he
  · rename_i u v hu hv
    simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,bne_iff_ne] at he
    rcases he with ⟨⟨⟨⟨⟨he,hb⟩,hs⟩,ht⟩,hn⟩,hh⟩
    have ha := h _ (List.mem_of_getElem? hu)
    rw [he] at ha
    exact D.separate _ _ _ ha (h _ (List.mem_of_getElem? hv)) s t hs ht hn hb hh
  contradiction

theorem empty (t : Plan) (h : D.Given C) (a : Satisfies D.v H) (ht : t.check S C H) : False := by
  induction t generalizing C H with
  | clash r s t => exact D.collided h ht
  | deny u => exact reject (combine a u) ht
  | ban p k m u n v =>
    simp only [Plan.check,Bool.and_eq_true,decide_eq_true_eq] at ht
    obtain ⟨⟨hb,hu⟩,hv⟩ := ht
    have hx := unweight (combine a u) hu
    have hy := unweight (combine a v) hv
    simp [on,off,Row.eval] at hx hy
    apply D.avoid p hb k
    unfold coord
    linarith
  | pick n r b x y z ix iy iz =>
    simp only [Plan.check,Bool.and_eq_true] at ht
    rcases D.split _ _ (D.found h n r) b with hw|hw|hw
    · exact ix (h.add hw) a ht.1.1
    · exact iy (h.add hw) a ht.1.2
    exact iz (h.add hw) a ht.2
  | cut r k x y z ix iy iz =>
    simp only [Plan.check,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,beq_iff_eq] at ht
    rcases D.window _ _ (D.found h false r) k with hw|hw|hw
    · exact ix h (a.cons hw) ht.1.1
    · exact iy h (a.cons hw) ht.1.2
    obtain ⟨hh,hf,hw⟩ := hw
    rcases ht.2 with ((hb|hb)|hb)|hz
    · exact hh hb
    · exact hf hb
    · exact D.avoid _ hb k hw
    have ho : (on (locate C false r).2 k).ok D.v ∧ (off (locate C false r).2 k).ok D.v := by
      simp [Row.ok,Row.eval,on,off]
      unfold coord at hw
      constructor <;> linarith
    exact iz h ((a.cons ho.2).cons ho.1) hz


theorem blocked (h : Closed S) : ¬Nonempty (Board S) := by
  rintro ⟨D⟩
  obtain ⟨t,ht⟩ := h
  exact D.empty t (by intro u he;cases he) D.initial ht

end Board
end Hepta.Mix.Play

