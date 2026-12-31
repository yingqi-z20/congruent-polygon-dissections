module

public import Poly.TriChamberMove

@[expose] public section

/-! Combine an exact cover of each board, and reindex the chamber partition
by a motion and a directed arm. The center contributes twice per piece. -/

noncomputable section
namespace Poly.TriChamber
open Set Hepta TriBoard Boards

variable {N m : ℕ} {G H : Type}

def deck (m : ℕ) (u : G → Bool) (p : G → Piece) (g : G) (r : Spot m) : Key :=
  packKey (u g) ((p g).loc r)

def upper : G ⊕ H → Bool := Sum.elim (fun _ => false) (fun _ => true)

section Combine

variable {p : G → Piece} {q : H → Piece}
  (hp : Cover m (board N false) p) (hq : Cover m (board N true) q)
include hp hq

private theorem deck_fits (g : G ⊕ H) (r : Spot m) :
    (deck m upper (Sum.elim p q) g r).Fits N := by
  cases g with
  | inl g => exact hp.fits g r
  | inr g => exact hq.fits g r

private theorem deck_inj : Function.Injective
    (fun x : (G ⊕ H) × Spot m => deck m upper (Sum.elim p q) x.1 x.2) := by
  rintro ⟨g|g,r⟩ ⟨h|h,t⟩ he <;> obtain ⟨e,el⟩ := packKey_inj he
  · obtain ⟨rfl,rfl⟩ := hp.inj el
    rfl
  · contradiction
  · contradiction
  · obtain ⟨rfl,rfl⟩ := hq.inj el
    rfl

private theorem deck_onto (k : Key) (hk : k.Fits N) :
    ∃ x : (G ⊕ H) × Spot m, deck m upper (Sum.elim p q) x.1 x.2 = k := by
  rcases k with ⟨_|_,x,y⟩
  · obtain ⟨g,r,he⟩ := hp.onto (x,y) hk
    refine ⟨(.inl g,r), ?_⟩
    exact congrArg (packKey false) he
  · obtain ⟨g,r,he⟩ := hq.onto (x,y) hk
    refine ⟨(.inr g,r), ?_⟩
    exact congrArg (packKey true) he

theorem combined : Packed N (deck m upper (Sum.elim p q)) := by
  refine ⟨deck_fits hp hq, fun k => ⟨fun hk => ?_, ?_⟩⟩
  · obtain ⟨x,hx⟩ := deck_onto hp hq k hk
    exact ⟨x,hx,fun _ hy => deck_inj hp hq (hy.trans hx.symm)⟩
  · rintro ⟨x,rfl,_⟩
    exact deck_fits hp hq _ _

end Combine

def target (p : G → Piece) (v : Move m × G × Bool) : (G × Spot m) × Pose :=
  ((v.2.1,spot v.1 v.2.2), compose (pose v.1) (align v.2.2 ((p v.2.1).ax v.2.2)))

theorem target_inj (p : G → Piece) : Function.Injective (target (m := m) p) := by
  rintro ⟨r,g,b⟩ ⟨r',g',b'⟩ he
  simp only [target, Prod.mk.injEq] at he
  obtain ⟨⟨rfl,hs⟩,hp⟩ := he
  have e : (r,b) = (r',b') := path_inj (p g) (Prod.ext hs hp)
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
  rfl

theorem move_count (m : ℕ) : Fintype.card (Move m) = 3*(2*m+1) := by
  simp [Move, Pose]
  ring

theorem target_bij [Fintype G] (p : G → Piece) : Function.Bijective (target (m := m) p) := by
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨target_inj p,?_⟩
  simp [Move, Pose, Spot]
  ring

def cell (N : ℕ) (u : G → Bool) (p : G → Piece) (x : G × Bool) : Set ℂ :=
  fragment N (u x.1) (p x.1) x.2

variable {u : G → Bool} {p : G → Piece}

theorem fine [Fintype G] (hN : 0 < N) (h : Packed N (deck m u p)) :
    Tiling (frame 3 1) (fun v : Move m × G × Bool => motion N v.1 '' cell N u p v.2) := by
  have hg := (chambers hN h).reindex (Equiv.ofBijective _ (target_bij (m := m) p))
  simp only [cell,motion_fragment]
  exact hg

theorem group_nonempty (hN : 0 < N) (h : Packed N (deck m u p)) : Nonempty G := by
  obtain ⟨⟨g,_⟩,_,_⟩ := (h.exact_cover ⟨false,0,0⟩).mp (by simp [Key.Fits,hN])
  exact ⟨g⟩

theorem splits_deck [Fintype G] (hN : 0 < N) (h : Packed N (deck m u p)) :
    Splits 3 (3*(2*m+1)) := by
  let := group_nonempty hN h
  exact splits_of_cells (motion (m := m) N) (cell N u p) (fun _ => fragment_cell hN _ _ _)
    (fine hN h) (move_count m)

end Poly.TriChamber
