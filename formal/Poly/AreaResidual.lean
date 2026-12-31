module

public import Poly.AreaShifts
public import Poly.DiameterLine
public import Poly.DiameterArea

@[expose] public section

/-! Translation-invariant endpoint functionals. For any group of
translations, one can subtract a point weight and determinants in the
prescribed subgroup. The residual is constant on each line at points of
the translation group. -/

noncomputable section
namespace Poly.Area.Shifts
open Hepta Set Complex Function Diam

variable {s : ℕ} (L : Shifts s) {d x y z t : ℂ}

def lineOrbit (d z : ℂ) := {u | ∃ t ∈ L.P, foot d z - foot d t = u}

private theorem lineOrbit_ne (d z : ℂ) : (L.lineOrbit d z).Nonempty :=
  ⟨_, 0, L.P.zero_mem, rfl⟩

private theorem lineOrbit_shift (d z : ℂ) (ht : t ∈ L.P) :
    L.lineOrbit d (z+t) = L.lineOrbit d z := by
  ext u
  constructor
  · rintro ⟨p, hp, rfl⟩
    refine ⟨p-t,L.P.sub_mem hp ht,?_⟩
    rw [foot_sub,foot_add]
    abel
  · rintro ⟨p,hp,rfl⟩
    refine ⟨p+t,L.P.add_mem hp ht,?_⟩
    rw [foot_add,foot_add]
    abel

def lifts (d z : ℂ) : Set ℂ :=
  {p | p ∈ L.P ∧ foot d z - foot d p = select (L.lineOrbit d z)}

def lift (d z : ℂ) : ℂ := select (L.lifts d z)

private theorem lift_mem (d z : ℂ) : L.lift d z ∈ L.lifts d z :=
  select_mem (select_mem (L.lineOrbit_ne d z) : select (L.lineOrbit d z) ∈ L.lineOrbit d z)

private theorem lift_zero (d : ℂ) : L.lift d 0 = 0 := by
  have h : (0 : ℂ) ∈ L.lineOrbit d 0 := ⟨0,L.P.zero_mem,sub_self _⟩
  exact select_zero (show (0 : ℂ) ∈ L.lifts d 0 from
    ⟨L.P.zero_mem,(sub_self _).trans (select_zero h).symm⟩)

private theorem lift_same (h : foot d x = foot d y) : L.lift d x = L.lift d y := by
  unfold lift lifts lineOrbit
  simp only [h]

private theorem lift_add (d z : ℂ) (ht : t ∈ L.P) :
    foot d (L.lift d (z+t)) = foot d (L.lift d z) + foot d t := by
  have he := (L.lift_mem d (z+t)).2
  rw [L.lineOrbit_shift d z ht,foot_add,← (L.lift_mem d z).2] at he
  linear_combination -he

private theorem lift_rep (hs : 0 < s) (d z : ℂ) :
    foot d (z-L.rep z+L.lift d (L.rep z)) = foot d (L.lift d z) := by
  have h := L.lift_add d (L.rep z) (L.diff_rep hs z)
  rw [add_sub_cancel,add_comm] at h
  rw [foot_add,← h]

def localTerm (d z : ℂ) : ℂ :=
  wedge (L.lift d z) (z-L.rep z) +
    wedge (L.lift d z-(z-L.rep z)) (L.lift d (L.rep z))

private theorem local_mem (hs : 0 < s) (d z : ℂ) : L.localTerm d z ∈ L.values := by
  have hl := (L.lift_mem d z).1
  have hr := L.diff_rep hs z
  exact L.values.add_mem (L.wedge_mem hl (.inl hr))
    (L.wedge_mem (L.P.sub_mem hl hr) (.inl (L.lift_mem d _).1))

def residual (d z : ℂ) : ℂ := areaWeight d z - wedge z (L.rep z) - L.localTerm d z

private theorem residual_change (hs : 0 < s) (d z : ℂ) (ht : t ∈ L.P) :
    L.residual d (z+t) - L.residual d z =
      wedge (foot d z) t + wedge (foot d t-t) (foot d z) + wedge (foot d t) t -
      wedge (L.lift d (z+t)-L.lift d z-t) (foot d (L.lift d z)) -
      wedge (L.lift d (z+t)) t := by
  have hh : foot d (L.lift d (z+t)-L.lift d z-t) = 0 := by
    rw [foot_sub,foot_sub,L.lift_add d z ht]
    abel
  have hpar := wedge_of_parallel hh (z-L.rep z+L.lift d (L.rep z))
  rw [L.lift_rep hs d z] at hpar
  have ha := areaWeight_shift d z t
  simp only [residual,localTerm,L.rep_shift z ht,wedge_add_left,wedge_add_right,
    wedge_sub_left,wedge_sub_right] at hpar ha ⊢
  linear_combination ha - hpar

theorem residual_shift (hs : 0 < s) (hd : d ≠ 0) {P : Set ℂ} (hp : Region P) (ht : t ∈ L.P) :
    ev d (L.residual d) (shift t P) = ev d (L.residual d) P := by
  rw [ev_shift, ← sub_eq_zero, ← ev_sub hp hd]
  apply tip_weighted_sum hp hd
  intro a b hab
  have hf := foot_same hd hab
  have hft : foot d (a+t) = foot d (b+t) := by rw [foot_add,foot_add,hf]
  rw [L.residual_change hs _ _ ht,L.residual_change hs _ _ ht,hf,
    L.lift_same hf,L.lift_same hft]

private theorem residual_mem (hd : d ≠ 0) (hz : z ∈ L.P) :
    L.residual d z = wedge (foot d z - L.lift d z) (foot d z) := by
  have hf : foot d (L.lift d z) = foot d z := by
    simpa only [zero_add,L.lift_zero,foot_zero] using L.lift_add d 0 hz
  have hp : foot d (foot d z-L.lift d z) = 0 := by
    rw [foot_sub,foot_idem hd,hf,sub_self]
  rw [← wedge_of_parallel hp z]
  simp only [residual,localTerm,L.rep_mem hz,L.lift_zero,wedge_zero_right,
    sub_zero,add_zero,areaWeight,wedge_sub_left]

theorem residual_same (hd : d ≠ 0) (hx : x ∈ L.P) (hy : y ∈ L.P)
    (he : foot d x = foot d y) : L.residual d x = L.residual d y := by
  rw [L.residual_mem hd hx, L.residual_mem hd hy,he,L.lift_same he]

open Classical in
def correction (z : ℂ) : ℂ := if L.special z then 0 else wedge z (L.rep z)

def adjusted (d z : ℂ) := areaWeight d z - L.correction z

theorem adjusted_slice (hs : 0 < s) (hd : d ≠ 0) {P : Set ℂ} (hp : Region P) :
    ev d (L.adjusted d) P - ev d (L.residual d) P ∈ L.values := by
  rw [← ev_sub hp hd]
  unfold ev
  rw [finsum_eq_sum _ (finite_ev hp hd _)]
  apply L.values.sum_mem
  intro z _
  apply L.values.zsmul_mem
  rw [adjusted,residual,show areaWeight d z - L.correction z -
    (areaWeight d z - wedge z (L.rep z) - L.localTerm d z) =
      wedge z (L.rep z) - L.correction z + L.localTerm d z by abel]
  apply L.values.add_mem _ (L.local_mem hs d z)
  unfold correction
  split
  · rename_i hz
    have h := L.wedge_mem (L.diff_rep hs z) hz
    rw [sub_zero]
    rwa [wedge_sub_left,wedge_self,wedge_swap (L.rep z),sub_neg_eq_add,zero_add] at h
  · rw [sub_self]
    exact L.values.zero_mem

theorem adjusted_turn (hs : 0 < s) {u : Circle} (hu : (u:ℂ)^s = 1) (d : ℂ) (P : Set ℂ) :
    ev ((u:ℂ)*d) (L.adjusted ((u:ℂ)*d)) (turn u P) = ev d (L.adjusted d) P := by
  rw [ev_turn]
  have he (z : ℂ) : L.adjusted ((u:ℂ)*d) (u*z) = L.adjusted d z := by
    rw [adjusted,adjusted,areaWeight,areaWeight,foot_turn (Circle.coe_ne_zero u),
      wedge_turn (Circle.norm_coe u),correction,correction,L.special_iff hs hu]
    split
    · rfl
    · rename_i hz
      rw [L.rep_turn hs hu hz,wedge_turn (Circle.norm_coe u)]
  simp only [he]

theorem adjusted_neg (d : ℂ) (P : Set ℂ) :
    ev (-d) (L.adjusted (-d)) P = ev d (L.adjusted d) P := by
  have h : L.adjusted (-d) = L.adjusted d := by
    funext z
    simp only [adjusted,areaWeight,foot_neg_dir]
  rw [h,ev_neg_dir]

theorem adjusted_total (hd : d ≠ 0) {P : Set ℂ} (hp : Region P) :
    (∑ᶠ y : Circle, ev ((y:ℂ)*d) (L.adjusted ((y:ℂ)*d)) P) = totalArea d P := by
  have hx (y : Circle) : ev ((y:ℂ)*d) (L.adjusted ((y:ℂ)*d)) P =
      ev ((y:ℂ)*d) (areaWeight ((y:ℂ)*d)) P - ev ((y:ℂ)*d) L.correction P :=
    ev_sub hp (mul_ne_zero (Circle.coe_ne_zero y) hd) _ _
  simp_rw [hx]
  rw [finsum_sub_distrib (ev_finite_angle hp hd areaWeight)
    (ev_finite_angle hp hd (fun _ => L.correction))]
  have hc : (∑ᶠ y : Circle, ev ((y:ℂ)*d) L.correction P) = 0 := tip_weight_all hp hd _
  rw [hc,sub_zero]
  rfl

end Poly.Area.Shifts
