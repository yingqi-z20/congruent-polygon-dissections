module
public import Hepta.DeleteColumns
public import Hepta.ThinSpectrum

@[expose] public section
noncomputable section
namespace Hepta
open Complex
open scoped ComplexConjugate

open Function Finset Matrix
namespace Diagram
variable {g : Fin 5 → Placement} {m : ℕ} [NeZero m] (D : Diagram g m) {L : Layout 7}

theorem bound_free (hg : L.realizes g) (h7 : 7 ∣ m) {H : Type} [Fintype H]
    {e : H → Deck m} (he : Freely D.matrix e) :
    4 * groups m + Fintype.card H ≤ nullity (D.angular ℂ) := by
  apply he.budget
  intro T _ d hd
  let B := D.matrix.submatrix id d
  let h := NeZero.pos m
  let y := fun a : Fin (groups m) => Cycle.basic h a.val
  have ha := endpoint_bound true B
    (fun a => D.posMark (y a).val) (fun a => D.negMark (y a).val)
    (fun a i => (root m)^a.val * root 7 ^ (i.val+1))
    (fun a => root m^a.val) (fun j => D.columns (d j)) (fun a => D.marks h7 (y a))
    (direction_basis h) (by simp) (fun a i => by
      obtain ⟨u,hu⟩ := D.endpoints hg (y a).val (i.val+1)
      obtain ⟨v,hv⟩ := hd u
      exact ⟨v,hv.trans hu⟩)
  simp only [Fintype.card_fin,Counts,demand,ite_true] at ha
  have ht := rank_nullity (B.map intoFrac)
  exact le_trans (by omega : 4*groups m ≤ nullity (B.map intoFrac))
    (specialization_bound B (collapse ℂ))

end Diagram

namespace Mirror.Frame
variable (F : Frame)

theorem min_groups : 16 ≤ 4 * groups F.m := by
  have ht : 24 ≤ F.m.totient := by
    by_contra! h
    have := small21 F.mpos h F.dvd21
    have := F.large
    omega
  rw [groups_eq (show 7 ∣ F.m from F.L.seven_dvd_order)] at ht
  omega

theorem too_free {e : Bool × Fin F.q → Deck F.m} (he : Freely F.D.matrix e) : False := by
  have hl := F.D.bound_free F.realizes F.L.seven_dvd_order he
  rw [Fintype.card_prod,Fintype.card_bool,Fintype.card_fin] at hl
  have := F.min_groups
  have := F.thin
  omega

end Mirror.Frame
end Hepta

