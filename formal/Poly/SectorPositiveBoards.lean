module

public import Poly.SectorModel
public import Poly.Boards
public import Poly.BoardsTri

@[expose] public section

/-! Real-shift sector labels for the three-cell and five-cell board
constructions. The source slot and the shifted slot share a signed chart. -/

noncomputable section
namespace Poly.Boards
open Set Hepta Complex
open scoped ComplexConjugate

/-- Lift any packed slot, with its optional conjugation and sign,
into a fixed signed reference sector. -/
theorem signed_slot {m n : ℕ} [NeZero m] {G R : Type} [Finite G] [Finite R]
    {key : G → R → Key} (hpack : Packed m key) (hn : 3 ≤ n) (g : G)
    (r : R) (s b : Bool) {u : ℤ} (hu : u = 1 ∨ u = -1) {p : XY} (hp : p ∈ base) :
    (u:ℂ) * (if b then conj (Mesh.value m n (key g r) s p)
      else Mesh.value m n (key g r) s p) ∈
      Lift.mark n (decide (u = -1),b) '' Lift.triangle := by
  let q := key g r
  let o : Fin n := ⟨0,by omega⟩
  let w := Mesh.locate m q s (smallMap q.upper p)
  have h : Mesh.place m hn o q s p ∈ sec n o :=
    (Mesh.atom_tiling m key hpack hn o).sub (g,r,s) ⟨p,hp,rfl⟩
  rw [Mesh.place_apply,secEquiv_mem_sec] at h
  refine ⟨w,h,?_⟩
  change _ = (u:ℂ) * (if b then conj ((w.1:ℂ)+w.2*root n) else (w.1:ℂ)+w.2*root n)
  rcases hu with rfl|rfl <;> cases b <;> simp [Lift.mark_apply]

variable {a : ℕ}

private def sectorMove : Move a → Lift.Move
  | .inl i => ⟨i.val,false,0⟩
  | .inr (i,false) => ⟨3*i.val,false,1/15⟩
  | .inr (i,true) => ⟨3*i.val+2,true,1/15⟩

private def sectorTag (f : Fragment) : Lift.Label :=
  (decide ((block f.1).step f.2 = -1),skew f.2)

private theorem sector_action (m : Move a) :
    Lift.action (6*a) (sectorMove m) = motion m := by
  apply IsometryEquiv.ext
  intro z
  rcases m with i|⟨i,_|_⟩ <;> simp [Lift.action_apply,sectorMove,motion]

private theorem sector_slot (ha : 0 < a) (g : GroupId) (j : Arm) (t : Slot) {p : XY}
    (hp : p ∈ base) :
    ((block g).step j : ℂ) * (if skew j then (root (6*a))⁻¹ else 1) *
      value (6*a) (block g) t p ∈ Lift.mark (6*a) (sectorTag (g,j)) '' Lift.triangle := by
  simp only [sectorTag,value]
  cases h : skew j
  · simpa only [Bool.false_eq_true,ite_false,mul_one] using
      signed_slot packed (sides_ge ha) g t.1 t.2 false (step_sign g j) hp
  · have hm := signed_slot packed (sides_ge ha) g t.1 (!t.2) true (step_sign g j) hp
    simp only [ite_true,Mesh.mirror_value,map_mul,Mesh.conj_root,conj_conj] at hm
    simpa only [ite_true,mul_assoc] using hm

private theorem sector_legal (ha : 0 < a) (m : Move a) (f : Fragment) (z : ℂ)
    (hz : z ∈ fragment a f) :
    z + ((sectorMove m).shift : ℂ) ∈ Lift.mark (6*a) (sectorTag f) '' Lift.triangle := by
  rcases f with ⟨g,j⟩
  obtain ⟨p,hp,rfl⟩ := hz
  rcases m with i|⟨i,_|_⟩
  · simp only [sectorMove,ofReal_zero,add_zero]
    exact sector_slot ha g j (source j) hp
  all_goals
    simp only [sectorMove,ofReal_div,ofReal_one,ofReal_ofNat,shift_point]
    exact sector_slot ha g j (center j) hp

theorem sector_model (ha : 0 < a) : Lift.Model (6*a) (10*a) := by
  apply Lift.model_of_fragments (by omega : 2 ≤ 3*a) (by omega) (move_count a)
    (fragment a) (fragment_cell ha) sectorTag sectorMove
    ⟨.inl ⟨0,by omega⟩,rfl⟩ (sector_legal ha)
  simp_rw [sector_action]
  exact coarse_tiling ha

end Poly.Boards

namespace Poly.TriBoards
open Set Hepta Complex
open scoped ComplexConjugate

variable {a d : ℕ}

private def sectorMove (d : ℕ) (m : Move a) : Lift.Move :=
  ⟨d*m.2.val + (if m.1 = 1 then 1 else 0), decide (m.1 = 1),
    if m.1 = 2 then 1/9 else 0⟩

private def sectorTag (f : Fragment d) : Lift.Label :=
  (decide ((block f.2.1).step f.2.2 = -1),backward f.1)

private theorem sector_action (m : Move a) :
    Lift.action (d*(2*a)) (sectorMove d m) = motion d m := by
  apply IsometryEquiv.ext
  intro z
  rcases m with ⟨c,i⟩
  have hr (w : ℂ) : IsometryEquiv.refl ℂ w = w := rfl
  fin_cases c <;> simp [Lift.action_apply,sectorMove,motion,pow_succ,mul_assoc,hr]

private theorem sector_legal (hn : 3 ≤ d*(2*a)) (m : Move a) (f : Fragment d) (z : ℂ)
    (hz : z ∈ fragment a f) :
    z + ((sectorMove d m).shift : ℂ) ∈
      Lift.mark (d*(2*a)) (sectorTag f) '' Lift.triangle := by
  rcases f with ⟨b,g,s⟩
  obtain ⟨p,hp,rfl⟩ := hz
  by_cases h : m.1 = 2
  · simp only [sectorMove,h,ite_true,ofReal_div,ofReal_one,ofReal_ofNat,shift_point]
    exact Boards.signed_slot packed hn g 0 s (backward b) (step_sign g s) hp
  · simp only [sectorMove,h,ite_false,ofReal_zero,add_zero]
    exact Boards.signed_slot packed hn g (arm s) s (backward b) (step_sign g s) hp

theorem sector_model (hd : d = 1 ∨ d = 2) (hn : 3 ≤ d*(2*a)) :
    Lift.Model (d*(2*a)) (6*a) := by
  have he : d*(2*a) = 2*(d*a) := by ring
  have ha : 0 < a := by by_contra! h; simp [Nat.eq_zero_of_le_zero h] at hn
  apply Lift.model_of_fragments (by omega : 2 ≤ d*a) he (move_count a)
    (fragment a) (fragment_cell hn) sectorTag (sectorMove d)
    ⟨(0,⟨0,by omega⟩),rfl⟩ (sector_legal hn)
  simp_rw [sector_action]
  exact coarse_tiling hd hn

end Poly.TriBoards
