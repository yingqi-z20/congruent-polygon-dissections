module

public import Rounding.FeasibleCycles
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

@[expose] public section

/-! The amount by which a scalar leaves its interval is affine on
every closed unit interval with consecutive integer endpoints. -/

noncomputable section
namespace Rounding.Graph.Routing
open Finset
open scoped Classical

variable {E : Type} {l h x y : ℝ}

def cost (l h x : ℝ) := max (l-x) 0 + max (x-h) 0

def total (s : Finset E) (lo hi g : E → ℝ) := ∑ i ∈ s, cost (lo i) (hi i) (g i)

theorem cost_nonneg (l h x) : 0 ≤ cost l h x :=
  add_nonneg (le_max_right ..) (le_max_right ..)

theorem total_nonneg (s : Finset E) (lo hi g : E → ℝ) : 0 ≤ total s lo hi g :=
  Finset.sum_nonneg (fun _ _ => cost_nonneg ..)

theorem cost_le_total {s : Finset E} (lo hi g : E → ℝ) {i} (hi' : i ∈ s) :
    cost (lo i) (hi i) (g i) ≤ total s lo hi g :=
  single_le_sum (f := fun j => cost (lo j) (hi j) (g j)) (fun _ _ => cost_nonneg ..) hi'

theorem cost_low (hb : l ≤ h) (hx : x ≤ l) : cost l h x = l-x := by
  rw [cost,max_eq_left (sub_nonneg.mpr hx),max_eq_right (sub_nonpos.mpr (hx.trans hb)),add_zero]

theorem cost_high (hb : l ≤ h) (hx : h ≤ x) : cost l h x = x-h := by
  rw [cost,max_eq_left (sub_nonneg.mpr hx),max_eq_right (sub_nonpos.mpr (hb.trans hx)),zero_add]

theorem cost_in (hx : l ≤ x ∧ x ≤ h) : cost l h x = 0 := by
  rw [cost,max_eq_right (sub_nonpos.mpr hx.1),max_eq_right (sub_nonpos.mpr hx.2),add_zero]

theorem cost_lt_one (hl : integral l) (hh : integral h) (hx : integral x) (hb : l ≤ h)
    (hc : cost l h x < 1) : l ≤ x ∧ x ≤ h := by
  obtain ⟨i,rfl⟩ := hl
  obtain ⟨j,rfl⟩ := hh
  obtain ⟨k,rfl⟩ := hx
  constructor
  · by_contra! ht
    rw [cost_low hb ht.le] at hc
    have hd : i-k < 1 := by exact_mod_cast hc
    exact (Int.cast_le.mpr (show i ≤ k by omega)).not_gt ht
  · by_contra! ht
    rw [cost_high hb ht.le] at hc
    have hd : k-j < 1 := by exact_mod_cast hc
    exact (Int.cast_le.mpr (show k ≤ j by omega)).not_gt ht

theorem floor_below (hl : integral l) (hx : l ≤ x) : l ≤ (⌊x⌋:ℝ) := by
  obtain ⟨i,rfl⟩ := hl
  exact Int.cast_le.mpr (Int.le_floor.mpr hx)

theorem floor_succ_above (hh : integral h) (hx : x < h) : (⌊x⌋:ℝ)+1 ≤ h := by
  obtain ⟨i,rfl⟩ := hh
  have ht := Int.floor_lt.mpr hx
  exact_mod_cast (show ⌊x⌋ + 1 ≤ i by omega)

def slope (l h x : ℝ) := if x < l then (-1:ℝ) else if h < x then 1 else 0

theorem cost_affine (hl : integral l) (hh : integral h) (hb : l ≤ h)
    (hx : ¬integral x) (hy : (⌊x⌋:ℝ) ≤ y ∧ y ≤ (⌊x⌋:ℝ)+1) :
    cost l h y = cost l h x + slope l h x * (y-x) := by
  by_cases hxl : x < l
  · have hy' := hy.2.trans (floor_succ_above hl hxl)
    rw [cost_low hb hy',cost_low hb hxl.le,slope,ite_eq_left hxl]
    ring
  by_cases hhx : h < x
  · have hy' := (floor_below hh hhx.le).trans hy.1
    rw [cost_high hb hy',cost_high hb hhx.le,slope,ite_eq_right hxl,ite_eq_left hhx]
    ring
  have hxh := lt_of_le_of_ne (le_of_not_gt hhx) (by rintro rfl; exact hx hh)
  have hlx := le_of_not_gt hxl
  have hly := (floor_below hl hlx).trans hy.1
  have hyh := hy.2.trans (floor_succ_above hh hxh)
  rw [cost_in ⟨hly,hyh⟩,cost_in ⟨hlx,hxh.le⟩,slope,ite_eq_right hxl,ite_eq_right hhx]
  ring

def dist (x c : ℝ) := if c = 1 then (⌊x⌋:ℝ)+1-x else x-(⌊x⌋:ℝ)

theorem dist_pos (hx : ¬integral x) (c : ℝ) : 0 < dist x c := by
  unfold dist
  split
  · exact sub_pos.mpr (Int.lt_floor_add_one x)
  exact sub_pos.mpr ((Int.floor_le x).lt_of_ne (fun h => hx ⟨_,h.symm⟩))

theorem dist_integer {c : ℝ} (hc : c = 1 ∨ c = -1) : integral (x + dist x c * c) := by
  rcases hc with rfl|rfl
  · exact ⟨⌊x⌋+1,by simp [dist]⟩
  · exact ⟨⌊x⌋,by rw [dist,ite_eq_right (by norm_num : (-1:ℝ)≠1)]; ring⟩

theorem dist_bounds {c d : ℝ} (hc : c = 1 ∨ c = -1) (hd : 0 ≤ d) (hle : d ≤ dist x c) :
    (⌊x⌋:ℝ) ≤ x+d*c ∧ x+d*c ≤ (⌊x⌋:ℝ)+1 := by
  rcases hc with rfl|rfl
  · rw [dist,ite_eq_left rfl] at hle
    constructor <;> linarith [Int.floor_le x]
  rw [dist,ite_eq_right (by norm_num : (-1:ℝ)≠1)] at hle
  constructor <;> linarith [Int.lt_floor_add_one x]

end Rounding.Graph.Routing
