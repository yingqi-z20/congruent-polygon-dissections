module

public import Poly.TriChamberPack

@[expose] public section

/-! Geometric reductions in §1 of `triangle_more/result/证明.md` and
§1 of `triangle_more/result/double/证明.md`. A legal cover of both
boards gives 3(2m+1) congruent pieces. Pairing the directed arms adds
a common translation and halves the number of prototype chambers. -/

noncomputable section
namespace Poly
open Set Hepta

namespace TriChamber
open TriBoard Boards

variable {N m s : ℕ} {G H I J : Type} {u : G → Bool} {p : G → Piece}

/-- The two arms of a pair give translates of the same chamber. -/
theorem paired_shift (N s : ℕ) (b : Bool) (p : G → Piece) (x y : G × Bool)
    (h : y.2 = x.2 ∧ (p y.1).ax y.2 = (p x.1).ax x.2 ∧
      (p y.1).c = (p x.1).c + s • (p x.1).d x.2) :
    advance N s '' fragment N b (p x.1) x.2 = fragment N b (p y.1) y.2 := by
  rw [fragment,fragment,advance_chamber,h.2.2,h.2.1,h.1]
  rfl

def combinePairs (e : I × Bool ≃ G × Bool) (f : J × Bool ≃ H × Bool) :
    (I ⊕ J) × Bool ≃ (G ⊕ H) × Bool :=
  (Equiv.sumProdDistrib I J Bool).trans
    ((Equiv.sumCongr e f).trans (Equiv.sumProdDistrib G H Bool).symm)

def doubleMotion (N s : ℕ) (v : Bool × Move m) : Iso :=
  (if v.1 then advance N s else IsometryEquiv.refl ℂ).trans (motion N v.2)

def doubleEquiv (m : ℕ) (e : I × Bool ≃ G × Bool) :
    (Bool × Move m) × I ≃ Move m × G × Bool where
  toFun v := (v.1.2, e (v.2,v.1.1))
  invFun w := (((e.symm w.2).2,w.1),(e.symm w.2).1)
  left_inv v := by simp
  right_inv w := by simp

/-- Only the first arm of each pair belongs to the smaller prototype. -/
theorem double_fine [Fintype G] (hN : 0 < N) (h : Packed N (deck m u p))
    (e : I × Bool ≃ G × Bool)
    (ht : ∀ i, advance N s '' cell N u p (e (i,false)) = cell N u p (e (i,true))) :
    Tiling (frame 3 1)
      (fun v : (Bool × Move m) × I => doubleMotion N s v.1 '' cell N u p (e (v.2,false))) := by
  have hg := (fine hN h).reindex (doubleEquiv m e)
  have he : (fun v : (Bool × Move m) × I =>
      doubleMotion N s v.1 '' cell N u p (e (v.2,false))) =
      (fun v : (Bool × Move m) × I => motion N v.1.2 '' cell N u p (e (v.2,v.1.1))) := by
    funext v
    rcases v with ⟨⟨_|_,r⟩,i⟩
    · rfl
    · change (motion N r ∘ advance N s) '' cell N u p (e (i,false)) = _
      rw [image_comp, ht]
  rw [he]
  exact hg

theorem splits_paired [Fintype G] [Fintype I] (hN : 0 < N) (h : Packed N (deck m u p))
    (e : I × Bool ≃ G × Bool)
    (ht : ∀ i, advance N s '' cell N u p (e (i,false)) = cell N u p (e (i,true))) :
    Splits 3 (6*(2*m+1)) := by
  obtain ⟨g⟩ := group_nonempty hN h
  let : Nonempty I := ⟨(e.symm (g,false)).1⟩
  refine splits_of_cells (doubleMotion (m := m) N s) (fun i => cell N u p (e (i,false)))
    (fun _ => fragment_cell hN _ _ _) (double_fine hN h e ht) ?_
  rw [Fintype.card_prod,Fintype.card_bool,move_count]
  ring

end TriChamber

namespace TriBoard
open TriChamber

variable {N m s : ℕ}

/-- Odd case. The same argument allows length-zero arms with marked directions. -/
theorem Tiled.splits (hN : 0 < N) (h : ∀ b, Tiled m (board N b)) :
    Splits 3 (3*(2*m+1)) := by
  obtain ⟨G,_,p,hp⟩ := h false
  obtain ⟨H,_,q,hq⟩ := h true
  exact splits_deck hN (combined hp hq)

/-- Paired case. The geometric argument needs only the common shift
already specified by the pairing. -/
theorem Doubled.splits (hN : 0 < N) (h : ∀ b, Doubled m s (board N b)) :
    Splits 3 (6*(2*m+1)) := by
  obtain ⟨G,_,p,hp,I,_,e,he⟩ := h false
  obtain ⟨H,_,q,hq,J,_,f,hf⟩ := h true
  refine splits_paired (s := s) hN (combined hp hq) (combinePairs e f) ?_
  rintro (i|i)
  · exact paired_shift N s false p (e (i,false)) (e (i,true)) (he i)
  · exact paired_shift N s true q (f (i,false)) (f (i,true)) (hf i)

theorem splits_of_tiled (hN : 0 < N) (_hm : 1 ≤ m) (h : ∀ b, Tiled m (board N b)) :
    Splits 3 (3*(2*m+1)) := Tiled.splits hN h

theorem splits_of_doubled (hN : 0 < N) (_hm : 1 ≤ m) (_hs : m < s)
    (h : ∀ b, Doubled m s (board N b)) : Splits 3 (6*(2*m+1)) := Doubled.splits hN h

end TriBoard
end Poly
