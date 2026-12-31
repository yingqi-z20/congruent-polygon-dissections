module

public import Rounding.FeasibleCost

@[expose] public section

/-! Scalar progress along the segment from the current value x to a
fixed feasible target u. The next stop is the boundary of the interval
if x is outside, and u itself if x is inside. -/

noncomputable section
namespace Rounding.Graph.Routing

variable {l h u x y d c : ℝ}

def level (l h u x : ℝ) : ℕ :=
  if cost l h x = 0 then if x = u then 0 else 1 else 2

def radius (l h u x : ℝ) : ℝ :=
  if cost l h x = 0 then |u-x| else cost l h x

theorem radius_pos (l h : ℝ) (hu : u ≠ x) : 0 < radius l h u x := by
  unfold radius
  split
  · exact abs_pos.mpr (sub_ne_zero.mpr hu)
  · next hx => exact (cost_nonneg ..).lt_of_ne (Ne.symm hx)

def Progress (l h u x y d : ℝ) : Prop :=
  cost l h y ≤ cost l h x ∧ level l h u y ≤ level l h u x ∧
    (0 < cost l h x → cost l h y + d ≤ cost l h x) ∧
    (d = radius l h u x → level l h u y < level l h u x)

private theorem increasing (hu : l ≤ u ∧ u ≤ h) (hx : x < u)
    (hd : 0 ≤ d) (hr : d ≤ radius l h u x) : Progress l h u x (x+d) d := by
  by_cases hxl : x < l
  · have hb := hu.1.trans hu.2
    have hc := cost_low hb hxl.le
    have hcn : cost l h x ≠ 0 := hc.trans_ne (sub_pos.mpr hxl).ne'
    have he : radius l h u x = l-x := by rw [radius,ite_eq_right hcn,hc]
    rw [he] at hr
    have hc' := cost_low hb (show x+d ≤ l by linarith)
    unfold Progress
    refine ⟨by linarith,?_,fun _ => by linarith,?_⟩
    · rw [level,level,ite_eq_right hcn]
      split
      · split <;> decide
      · decide
    · intro hh
      have h₀ : cost l h (x+d) = 0 := by linarith
      rw [level,level,ite_eq_right hcn,ite_eq_left h₀]
      split <;> decide
  have hlx := le_of_not_gt hxl
  have hc := cost_in ⟨hlx,hx.le.trans hu.2⟩
  have he : radius l h u x = u-x := by rw [radius,ite_eq_left hc,abs_of_pos (sub_pos.mpr hx)]
  rw [he] at hr
  have hc' := cost_in (show l ≤ x+d ∧ x+d ≤ h by constructor <;> linarith [hu.2])
  unfold Progress
  rw [level,level,ite_eq_left hc,ite_eq_left hc',ite_eq_right hx.ne,hc,hc']
  refine ⟨le_rfl,?_,fun hz => (lt_irrefl _ hz).elim,?_⟩
  · split <;> decide
  intro hh
  rw [show x+d=u by linarith,ite_eq_left rfl]
  decide

private theorem cost_opp (l h x : ℝ) : cost (-h) (-l) (-x) = cost l h x := by
  rw [cost,cost,show -h - -x = x-h by ring,show -x - -l = l-x by ring,add_comm]

private theorem level_opp (l h u x : ℝ) : level (-h) (-l) (-u) (-x) = level l h u x := by
  simp only [level,cost_opp,neg_inj]

private theorem radius_opp (l h u x : ℝ) :
    radius (-h) (-l) (-u) (-x) = radius l h u x := by
  rw [radius,radius,cost_opp,show -u - -x = -(u-x) by ring,abs_neg]

theorem progress (hu : l ≤ u ∧ u ≤ h) (hc : c = 1 ∧ x < u ∨ c = -1 ∧ u < x)
    (hd : 0 ≤ d) (hr : d ≤ radius l h u x) : Progress l h u x (x+d*c) d := by
  rcases hc with ⟨rfl,hx⟩|⟨rfl,hx⟩
  · rw [mul_one]
    exact increasing hu hx hd hr
  have hr' := (radius_opp l h u x).symm ▸ hr
  have he := increasing (And.intro (neg_le_neg hu.2) (neg_le_neg hu.1)) (neg_lt_neg hx) hd hr'
  rw [show -x+d= -(x+d*(-1)) by ring] at he
  simpa only [Progress,cost_opp,level_opp,radius_opp] using he

end Rounding.Graph.Routing
