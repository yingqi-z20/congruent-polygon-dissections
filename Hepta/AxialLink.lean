module
public import Hepta.Recenter

@[expose] public section
noncomputable section
namespace Hepta.Mirror.Frame
open Complex Jet
open scoped ComplexConjugate

open Gr Finset
variable (F : Frame) {j k : ℕ}

open Pencil

variable {F} {s : ℕ} {A C z : ℂ} {v : State}

theorem diff_beam (F : Frame) (s p q z v) :
    sliceDiff (F.beam s p q 1 z v) =
      F.delta s p q * v false - z*conj (F.delta s p q)*v true := by
  simp only [sliceDiff_apply,beam_apply,delta,map_sub,Bool.not_false,Bool.not_true]
  ring

theorem Law.mixed (h : F.Law s z v) (ha : F.D.agrees s) (hs : 1≤s) (hc : F.Common C A) :
    C * F.delta (s-1) 0 0 * offsetDuo (conj A) v.1 v.2.1 false -
    z*conj C*conj (F.delta (s-1) 0 0)*offsetDuo (conj A) v.1 v.2.1 true +
    (conj C * F.delta (s+1) 0 0 * offsetDuo A v.1 v.2.2 false -
    z*C*conj (F.delta (s+1) 0 0)*offsetDuo A v.1 v.2.2 true) = 0 := by
  have he := h.second
  simp only [bend,map_add,F.diff_beam,hc.d_fwd,hc.d_back (show 1≤s+1 by omega),
    hc.d_mixed hs,Nat.sub_add_cancel hs,Nat.add_sub_cancel,F.delta_zero.mpr ha,
    map_mul,map_add,map_zero,starRingEnd_self_apply] at he
  simp only [offsetDuo,duo_true,duo_false,starRingEnd_self_apply]
  linear_combination he

theorem Law.link (h : F.Law s z v) (ha : F.D.agrees s) (hs : 1≤s)
    (hc : F.Common C A) (hn : C≠conj C) (hz : z≠0) :
    conj (sliceDiff (F.component (s-1))) * offsetDuo (conj A) v.1 v.2.1 true =
    conj (sliceDiff (F.component (s+1))) * offsetDuo A v.1 v.2.2 true := by
  have hm := (h.rear ha hs hc).diff
  have hp := (h.front ha hc).diff
  simp only [F.field_slope] at hm hp ⊢
  apply sub_eq_zero.mp
  apply (mul_eq_zero.mp (show z * (C-conj C) * _ = 0 from ?_)).resolve_left
    (mul_ne_zero hz (sub_ne_zero.mpr hn))
  linear_combination h.mixed ha hs hc - C * hm - conj C * hp

end Hepta.Mirror.Frame

