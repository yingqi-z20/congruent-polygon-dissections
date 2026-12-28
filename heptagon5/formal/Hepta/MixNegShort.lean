module
public import Hepta.MixForward

@[expose] public section
noncomputable section
namespace Hepta.Mirror.Hub.Normal
open Complex Jet
open scoped ComplexConjugate

open Gr Finset
variable {M : Hub} {j k : ℕ}

open Petal
open scoped Classical
variable {p : ℂ} (w : Germ M.L p) (g : Iso)

open Gap

open Mix Q42
open Filter hiding pi
open Real (pi)

variable {x y : ℝ}

open Play
variable (a : M.Normal x y)
include a


theorem short_rear (hd : 5/7<y-x) : ¬ M.E 64 27 := by
  intro h
  apply a.blocked shortBack_closed (by simp [shortBack]) _ h h
  intro r hr
  simp only [shortBack,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl|rfl <;> simp [Row.ok,Row.eval] <;> try constructor
  all_goals linarith [a.diff]

theorem short_size (hd : 5/7<y-x) (hc : M.c<0) : x+(1-y)≤1/4 := by
  by_contra! he
  apply a.blocked shortSum_closed (by simp [shortSum]) _ (M.e_lower hc) (M.e_lower hc)
  intro r hr
  simp only [shortSum,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl|rfl|rfl <;> simp [Row.ok,Row.eval] <;> try constructor
  all_goals linarith [a.diff]

theorem away13 (hd : 5/7<y-x) (hc : M.c<0) : 13/100< -M.c := by
  have h := M.lower_bound hc (by decide) (a.short_rear hd)
  rw [Nat.cast_ofNat] at h
  linarith only [h,sn27.1,mul_le_mul_of_nonneg_left sd27.2 (neg_nonneg.mpr hc.le)]

theorem outer_vertex (hd : 5/7<y-x) (hc : M.c<0) : ¬M.cluster (V 1) :=
  M.no_first (a.away13 hd hc) (a.short hd)

end Hepta.Mirror.Hub.Normal

