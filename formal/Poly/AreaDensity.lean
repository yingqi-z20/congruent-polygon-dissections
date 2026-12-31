module

public import Poly.AreaSpan
public import Mathlib.MeasureTheory.Integral.Bochner.Set

@[expose] public section

/-! Directional endpoint multiplicities depend only on the indicator
chain almost everywhere. On a generic side of the probe every indicator
is constant in a whole neighborhood. -/

noncomputable section
namespace Poly.Area.Chain
open Hepta Complex Set MeasureTheory Filter Topology Diam

variable {ι κ : Type*} [Fintype ι] [Fintype κ] (X : Chain ι) (Y : Chain κ)
  {P : Set ℂ} {z d e : ℂ}

def density (x : ℂ) : ℤ := ∑ i, X.weight i • mark (X.part i) x

/-- Signed area in ordinary planar Lebesgue measure. -/
def area : ℝ := ∫ x : ℂ, (X.density x:ℝ)

private theorem mark_indicator (P : Set ℂ) (z : ℂ) :
    (mark P z:ℝ) = P.indicator 1 z := by
  by_cases hz : z ∈ P
  · rw [mark_yes hz,indicator_of_mem hz]
    simp
  · rw [mark_no hz,indicator_of_notMem hz]
    simp

theorem area_eq_sum :
    X.area = ∑ i, (X.weight i:ℝ)*volume.real (X.part i) := by
  have hi (i : ι) : Integrable ((X.part i).indicator (1 : ℂ → ℝ)) volume := by
    rw [integrable_indicator_iff (X.region i).closed.measurableSet]
    exact integrableOn_const (region_compact (X.region i)).measure_lt_top.ne
  simp only [area,density,zsmul_eq_mul,Int.cast_sum,Int.cast_mul,Int.cast_id,mark_indicator]
  rw [integral_finsetSum Finset.univ (f := fun i x => (X.weight i:ℝ) *
    (X.part i).indicator 1 x) (fun i _ => (hi i).const_mul _)]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_const_mul,integral_indicator_one (X.region i).closed.measurableSet]

private def sectorValue (z d e : ℂ) : ℤ :=
  ∑ i, X.weight i • bit (Touch (X.part i) z d e)

private theorem mark_sector (hp : Region P) (he : (e/d).im ≠ 0) :
    ∀ᶠ x in probe z d e, ∀ᶠ y in 𝓝 x, mark P y = bit (Touch P z d e) := by
  by_cases h : Touch P z d e
  · rw [bit_true h]
    filter_upwards [hp.inside he h] with x hx
    filter_upwards [isOpen_interior.eventually_mem hx] with y hy
    exact mark_yes (interior_subset hy)
  · rw [bit_false h]
    have ho : ∀ᶠ x in probe z d e, x ∉ P := not_frequently.mp h
    filter_upwards [ho] with x hx
    filter_upwards [hp.closed.isOpen_compl.eventually_mem hx] with y hy
    exact mark_no hy

private theorem sector_constant (z : ℂ) (he : (e/d).im ≠ 0) :
    ∀ᶠ x in probe z d e, ∀ᶠ y in 𝓝 x, X.density y = X.sectorValue z d e := by
  have h : ∀ᶠ x in probe z d e, ∀ i : ι, ∀ᶠ y in 𝓝 x,
      mark (X.part i) y = bit (Touch (X.part i) z d e) :=
    eventually_all.mpr fun i => mark_sector (X.region i) he
  filter_upwards [h] with x hx
  filter_upwards [eventually_all.mpr hx] with y hy
  exact Finset.sum_congr rfl fun i _ => congrArg (X.weight i • ·) (hy i)

private theorem sector_eq (h : X.density =ᵐ[volume] Y.density) (z : ℂ)
    (he : (e/d).im ≠ 0) : X.sectorValue z d e = Y.sectorValue z d e := by
  obtain ⟨x,hx,hy⟩ := ((X.sector_constant z he).and (Y.sector_constant z he)).exists
  by_contra hne
  have hv : x ∈ interior {y | ¬ X.density y = Y.density y} := by
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [hx,hy] with y hx' hy' h'
    exact hne (hx'.symm.trans (h'.trans hy'))
  exact (volume.measure_pos_of_nonempty_interior ⟨x,hv⟩).ne' (ae_iff.mp h)

theorem flow_eq (h : X.density =ᵐ[volume] Y.density) (hd : d ≠ 0) (z : ℂ) :
    X.flow d z = Y.flow d z := by
  have eq (v : ℂ) (hv : v ≠ 0) :
      (∑ i, X.weight i • jump (X.part i) z v) =
      ∑ j, Y.weight j • jump (Y.part j) z v := by
    simp only [jump,smul_sub,Finset.sum_sub_distrib]
    exact congrArg₂ (· - ·) (X.sector_eq Y h z (left_ne hv)) (X.sector_eq Y h z (right_ne hv))
  simp only [flow,tip,smul_neg,smul_add,Finset.sum_neg_distrib,Finset.sum_add_distrib,
    eq d hd,eq (-d) (neg_ne_zero.mpr hd)]

theorem value_congr (h : X.density =ᵐ[volume] Y.density) (hd : d ≠ 0) (w : ℂ → ℂ) :
    X.value (ev d w) = Y.value (ev d w) := by
  rw [X.value_eq_flow hd,Y.value_eq_flow hd]
  simp_rw [X.flow_eq Y h hd]

theorem total_eq_sum (hd : d ≠ 0) :
    X.value (totalArea d) =
      ∑ᶠ u : Circle, X.value (ev ((u:ℂ)*d) (areaWeight ((u:ℂ)*d))) := by
  unfold value totalArea sliceArea
  rw [finsum_sum_comm Finset.univ (fun u : Circle => fun i =>
    X.weight i • ev ((u:ℂ)*d) (areaWeight ((u:ℂ)*d)) (X.part i))
    (fun i _ => (ev_finite_angle (X.region i) hd areaWeight).zsmul _)]
  simp only [smul_finsum]

theorem total_congr (h : X.density =ᵐ[volume] Y.density) (hd : d ≠ 0) :
    X.value (totalArea d) = Y.value (totalArea d) := by
  rw [X.total_eq_sum hd,Y.total_eq_sum hd]
  exact finsum_congr fun u => X.value_congr Y h (mul_ne_zero (Circle.coe_ne_zero u) hd) _

theorem area_congr (h : X.density =ᵐ[volume] Y.density) : X.area = Y.area :=
  integral_congr_ae (h.mono fun _ he => congrArg (Int.cast (R := ℝ)) he)

end Poly.Area.Chain
