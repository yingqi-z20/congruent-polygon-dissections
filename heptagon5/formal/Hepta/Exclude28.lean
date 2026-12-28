module
public import Hepta.Shift28

/-! The order 28 contradiction.  Its sole finite computation is
Hepta.Q28.checked, a proof by kernel reduction. -/

@[expose] public section
noncomputable section
namespace Hepta

namespace Q28.Residue
variable {P : Frame 28} {s : Standard P} (u : Residue s)

def evaluation := Lat.evaluate u.project rt rt_zero rt_add

def mat := P.matrix.map u.evaluation

theorem rows (f : Deck 28 → K) (hf : u.mat.mulVec f = 0) :
    u.data.Rows (fun j z => f (s.view false j z)) (fun j z => f (s.view true j z)) := by
  have eqn (b j z) :
      ∑ i, u.wt b j z (s.e i) * f (P.move (s.e i) (s.view b j z)) = 0 := by
    have hh := congrFun hf (s.view b j z)
    rw [mat,P.matrix_apply] at hh
    rw [← Equiv.sum_comp s.e] at hh
    simpa only [evaluation,Lat.eval_mon,wt,Pi.zero_apply] using hh
  refine ⟨funext (fun z => congrArg f (s.view_four false z)),
    funext (fun z => congrArg f (s.view_four true z)),?_⟩
  intro j z
  constructor
  · simpa only [Fin.sum_univ_five,s.move0,s.move1,s.move2,s.move3,s.move4,wt0,wt1,wt2,wt3,wt4,
      one_mul,Bool.not_false] using eqn false j z
  · simpa only [Fin.sum_univ_five,s.move0,s.back1,s.back2,s.move3,s.back4,wt0,wb1,wb2,wt3,wb4,
      one_mul,Bool.not_true] using eqn true (j+1) z

theorem six : nullity u.mat ≤ 6 :=
  Data.upper u.mat s.view s.view_onto u.nonzero u.rows

theorem eight : 8 ≤ nullity u.mat := by
  have he : 4 * groups 28 = 8 := by unfold groups; decide
  exact he ▸ P.bound s.bound u.evaluation

theorem impossible (u : Residue s) : False :=
  (show ¬(8:ℕ) ≤ 6 by decide) (u.eight.trans u.six)

end Q28.Residue

namespace Layout

theorem not_28 (L : Layout 7) : L.turnOrder ≠ 28 := by
  intro he
  obtain ⟨P,⟨s⟩⟩ := Q28.standard_of_order L he
  obtain ⟨u⟩ := s.residue
  exact u.impossible

theorem twenty_one (L : Layout 7) : 21 ∣ L.turnOrder :=
  L.order_or_28.resolve_right L.not_28

theorem Period.twenty_one {L : Layout 7} {m : ℕ} (h : L.Period m) : 21 ∣ m :=
  L.twenty_one.trans (Layout.turn_dvd h)

end Layout

/-- Consequence stated at the original Euclidean hypothesis. -/
theorem Five.required_order (h : Five 7) :
    ∃ L : Layout 7, 21 ∣ L.turnOrder ∧ L.turnOrder ≠ 28 := by
  obtain ⟨L⟩ := h.layout (by decide)
  exact ⟨L,L.twenty_one,L.not_28⟩

end Hepta

