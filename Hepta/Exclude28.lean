module
public import Hepta.Shift28

/-! The order 28 contradiction.  Its sole finite computation is
the check on projective representatives in Checked28. -/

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

theorem eight : 8 ≤ nullity u.mat := by
  have he : 4 * groups 28 = 8 := by unfold groups; decide
  exact he ▸ P.bound s.bound u.evaluation

/-- We can specialize again after multiplying the original additive functional
by any nonzero scalar. No claim about invariance of individual traces is needed. -/
def rescale (k : E) (hk : k ≠ 0) : Residue s where
  f := k • u.f
  nz := by
    intro he
    apply u.nz
    ext x
    have hx : k * u.f x = 0 := DFunLike.congr_fun he x
    exact (mul_eq_zero.mp hx).resolve_left hk
  fixed := fun x => congrArg (k * ·) (u.fixed x)
  even := fun x => congrArg (k * ·) (u.even x)

theorem data_rescale (k : E) (hk : k ≠ 0) :
    (u.rescale k hk).data = u.data.dilate k := by
  simp [rescale,data,pair,Data.dilate,mul_neg]

theorem normalize (u : Residue s) : ∃ v : Residue s, v.data.Canonical := by
  by_cases ha : u.data.a = 0
  · by_cases hb : u.data.b = 0
    · by_cases hc : u.data.c = 0
      · by_cases hd : u.data.d = 0
        · by_cases he : u.data.e = 0
          · have hf : u.data.f ≠ 0 := fun h => u.nonzero ⟨ha,hb,hc,hd,he,h⟩
            refine ⟨u.rescale _ (inv_ne_zero hf), ?_⟩
            rw [data_rescale]
            simp [Data.Canonical,Data.dilate,ha,hb,hc,hd,he,hf]
          · refine ⟨u.rescale _ (inv_ne_zero he), ?_⟩
            rw [data_rescale]
            simp [Data.Canonical,Data.dilate,ha,hb,hc,hd,he]
        · refine ⟨u.rescale _ (inv_ne_zero hd), ?_⟩
          rw [data_rescale]
          simp [Data.Canonical,Data.dilate,ha,hb,hc,hd]
      · refine ⟨u.rescale _ (inv_ne_zero hc), ?_⟩
        rw [data_rescale]
        simp [Data.Canonical,Data.dilate,ha,hb,hc]
    · refine ⟨u.rescale _ (inv_ne_zero hb), ?_⟩
      rw [data_rescale]
      simp [Data.Canonical,Data.dilate,ha,hb]
  · refine ⟨u.rescale _ (inv_ne_zero ha), ?_⟩
    rw [data_rescale]
    simp [Data.Canonical,Data.dilate,ha]

theorem four (u : Residue s) : ∃ w : Residue s, nullity w.mat ≤ 4 := by
  obtain ⟨v,hv⟩ := u.normalize
  obtain ⟨k,hk,h⟩ := v.data.pick hv
  let w := v.rescale k hk
  have hw : w.data.risks.card ≤ 2 := by
    rw [show w.data = v.data.dilate k from v.data_rescale k hk]
    exact h
  exact ⟨w, Data.upper w.mat s.view s.view_onto hw w.rows⟩

theorem impossible (u : Residue s) : False := by
  obtain ⟨w,hw⟩ := u.four
  exact (show ¬(8:ℕ) ≤ 4 by decide) (w.eight.trans hw)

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

