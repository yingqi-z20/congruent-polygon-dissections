module

public import Poly.OctBoundaryLift
public import Poly.OctBoundaryLocal

@[expose] public section

/-! Agreement at shared sweeps and on arbitrary overlaps. In particular the
argument allows different strips to meet only along part of a side. -/

noncomputable section
namespace Poly.HexStrip.Rows.Oct
open Set Hepta
variable {k m : ℕ} {R : Rows 4 k m} {D : R.PerpData} {G : Type} [Group G]
  (O : OddData D) (g : Dir → G)

theorem ratio (D : R.PerpData) (g : Dir → G) (d : Dir) (p x y : ℂ) (a : G) :
    (a * travel D g d p x)⁻¹ * (a * travel D g d p y) = travel D g d x y := by
  rw [mul_inv_rev,mul_assoc,inv_mul_cancel_left,travel_rev,travel_chain]

theorem arc (hf : Flat O g) {i : Index k m} {x y : ℂ}
    (hx : x ∈ R.T.tile i) (hy : y ∈ R.T.tile i) (hne : x ≠ y)
    (hm : Exposed R i ((1/2:ℝ) • (x+y))) :
    ∃ d : Dir, height (edge d) (y-x) = 0 ∧
      (localValue O g i x)⁻¹ * localValue O g i y = travel D g d x y := by
  have hu : height (edge (R.axis i.1)) (R.T.u i) = 0 :=
    (R.A.height_u R.hn _ _).mpr (R.hu _ _).symm
  have hv : height (edge (R.A.V i)) (R.T.v i) = 0 := (R.A.height_v R.hn _ _).mpr rfl
  refine on_side hx hy hne hm (fun x y => ∃ d : Dir, height (edge d) (y-x) = 0 ∧
      (localValue O g i x)⁻¹ * localValue O g i y = travel D g d x y) ?_ ?_ ?_ ?_
  · intro a _ b _
    refine ⟨R.A.V i,?_,?_⟩
    · rw [add_sub_add_left_eq_sub,← sub_smul,map_smul,hv,smul_zero]
    rw [local_left,local_left,ratio]
  · intro a _ b _
    refine ⟨R.A.V i,?_,?_⟩
    · rw [add_sub_add_left_eq_sub,← sub_smul,map_smul,hv,smul_zero]
    rw [local_right,local_right,ratio]
  · intro h a _ b _
    refine ⟨R.axis i.1,?_,?_⟩
    · rw [add_sub_add_left_eq_sub,← sub_smul,map_smul,hu,smul_zero]
    rw [local_start O g i h,local_start O g i h,ratio]
  · intro h a _ b _
    refine ⟨R.axis i.1,?_,?_⟩
    · rw [add_sub_add_left_eq_sub,← sub_smul,map_smul,hu,smul_zero]
    rw [local_finish O g i hf h,local_finish O g i hf h,ratio]

theorem unique_dir {x y : ℂ} (hne : x ≠ y) {i j : Dir}
    (hi : height (edge i) (y-x) = 0) (hj : height (edge j) (y-x) = 0) : i = j := by
  have hn : 3 ≤ 4 := by decide
  obtain ⟨a,ha,e⟩ := parallel_smul (edge_ne hn j) (sub_ne_zero.mpr hne.symm) hj
  rw [e,map_smul,smul_eq_mul,mul_eq_zero,or_iff_right ha,edge_height_eq hn] at hi
  exact hi

theorem compatible (hf : Flat O g) : PathLift.Compatible R.T.tile (localValue O g) := by
  intro i j x hxi y hyi hxj hyj
  by_cases hij : i = j
  · rw [hij]
  by_cases hxy : x = y
  · rw [hxy,inv_mul_cancel,inv_mul_cancel]
  by_cases hn : Next i j
  · rw [joint_eq O g hn hxi hxj,joint_eq O g hn hyi hyj]
  by_cases hn' : Next j i
  · rw [joint_eq O g hn' hxj hxi,joint_eq O g hn' hyj hyi]
  obtain ⟨d,hd,h⟩ := arc O g hf hxi hyi hxy (exposed_other hij hn hn' (mid_mem hxj hyj))
  obtain ⟨e,he,h'⟩ := arc O g hf hxj hyj hxy (exposed_other (Ne.symm hij) hn' hn (mid_mem hxi hyi))
  rw [h,h',unique_dir hxy hd he]

def Agrees (F : ℂ → G) : Prop :=
  ∀ i, ∀ x ∈ R.T.tile i, ∀ y ∈ R.T.tile i,
    (F x)⁻¹ * F y = (localValue O g i x)⁻¹ * localValue O g i y

theorem potential (hf : Flat O g) : ∃ F, Agrees O g F := by
  have hn : 0 < 2*4 := by decide
  have bounded : ∀ z ∈ frame (2*4) 1, ‖z‖ ≤ 1 := by
    have hsub : crown (2*4) 1 ⊆ Metric.closedBall (0:ℂ) 1 := by
      intro z hz
      rw [Metric.mem_closedBall,dist_zero_right]
      exact (crown_unit hn norm_one hz).le
    intro z hz
    simpa only [Metric.mem_closedBall,dist_zero_right] using
      (convexHull_min hsub (convex_closedBall (0:ℂ) 1) hz)
  exact PathLift.potential R.T.tile (localValue O g)
    (by rw [R.T.cover]; exact (crown_finite hn).isCompact_convexHull _)
    (by rw [R.T.cover]; exact convex_convexHull ..)
    (by rw [R.T.cover]; exact sec_origin_mem (by decide))
    (by rw [R.T.cover]; exact bounded)
    (fun i => (R.T.cell i).body.closed) (fun i => (R.T.cell i).body.convex.isPreconnected)
    (compatible O g hf)

end Poly.HexStrip.Rows.Oct
