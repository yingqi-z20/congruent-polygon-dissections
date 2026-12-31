module

public import Poly.OrbitGroupsBasic
public import Poly.SectorLiftArea
public import Mathlib.MeasureTheory.Integral.Bochner.Set

@[expose] public section

/-! Every group has the same mean orbit count, and the weighted counts
sum to the symmetry order away from seams. All weights are ordinary
natural numbers until passing to the area integrals. -/

noncomputable section
namespace Poly.OrbitGroups
open Set Hepta Common MeasureTheory
open scoped ENNReal Classical

variable {n k r : ℕ} {D : Dissection n k}

abbrev Group (n : ℕ) := Bool × Fin n

def mult (D : Dissection n k) (i : Fin k) (z : ℂ) : ℕ :=
  ∑ a : Group n, if z ∈ sym n a '' D.part i then 1 else 0

theorem mult_same (hn : 3 ≤ n) {i j : Fin k} (h : Same D i j) (z : ℂ) :
    mult D i z = mult D j z := by
  obtain ⟨g,hg,he⟩ := h
  obtain ⟨e,he'⟩ := sym_right_perm (by omega) g (center_fixed hn g hg) hg
  symm
  apply Fintype.sum_equiv e
  intro a
  rw [he',← he,image_image]
  rfl

private theorem compact_frame (hn : 0 < n) : IsCompact (frame n 1) :=
  (crown_finite hn).isCompact_convexHull ℝ

private theorem sub_frame (hn : 0 < n) (D : Dissection n k) (a : Group n) (i : Fin k) :
    sym n a '' D.part i ⊆ frame n 1 :=
  (image_mono (D.sub i)).trans (sym_frame hn a).subset

private theorem mult_sum_ae (hn : 0 < n) (D : Dissection n k) :
    ∀ᵐ z ∂volume.restrict (frame n 1), ∑ i, mult D i z = 2*n := by
  have clean : ∀ᵐ z ∂volume, ∀ a : Group n, ∀ i : Fin k,
      z ∈ sym n a '' D.part i → z ∈ interior (sym n a '' D.part i) := by
    refine ae_all_iff.mpr (fun a => ae_all_iff.mpr fun i => ae_iff.mpr ?_)
    exact measure_mono_null (fun z hz => not_imp.mp hz)
      (region_boundary_null ((D.region i).image (sym n a)))
  filter_upwards [ae_restrict_of_ae clean,
      ae_restrict_mem (μ := volume) (compact_frame hn).isClosed.measurableSet] with z hc hz
  have each (a : Group n) :
      (∑ i, if z ∈ sym n a '' D.part i then (1:ℕ) else 0) = 1 := by
    have ht := D.tiling.image (sym n a)
    rw [sym_frame hn] at ht
    obtain ⟨i,hi⟩ := mem_iUnion.mp (ht.cover.symm ▸ hz)
    rw [Fintype.sum_eq_single i,ite_eq_left hi]
    intro j hji
    exact ite_eq_right fun hj => disjoint_left.mp (ht.apart hji) (hc a j hj) (hc a i hi)
  unfold mult
  rw [Finset.sum_comm]
  simp_rw [each]
  simp [Group]

private theorem frame_area (D : Dissection n k) :
    volume.real (frame n 1) = k * volume.real D.P := by
  rw [D.tiling.area_sum D.region]
  simp [Dissection.part,area_image_iso _ D.shape.closed]

private theorem cast_mult (D : Dissection n k) (i : Fin k) (z : ℂ) :
    (mult D i z : ℝ) =
      ∑ a : Group n, (sym n a '' D.part i).indicator (1 : ℂ → ℝ) z := by
  simp [mult,indicator]

private theorem int_mult (hn : 0 < n) (D : Dissection n k) (i : Fin k) :
    Integrable (fun z => (mult D i z : ℝ)) (volume.restrict (frame n 1)) ∧
    (∫ z in frame n 1, (mult D i z : ℝ)) = (2*n:ℝ) * volume.real D.P := by
  let μ := volume.restrict (frame n 1)
  let _ : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr (compact_frame hn).measure_lt_top.ne
  let F (a : Group n) := (sym n a '' D.part i).indicator (1 : ℂ → ℝ)
  have good (a) : MeasurableSet (sym n a '' D.part i) :=
    ((D.region i).image (sym n a)).closed.measurableSet
  have integrable (a) : Integrable (F a) μ :=
    (integrable_const (1:ℝ)).indicator (good a)
  have eq (a) : (∫ z, F a z ∂μ) = volume.real D.P := by
    unfold F
    rw [integral_indicator_one (good a),measureReal_restrict_apply (good a),
      inter_eq_self_of_subset_left (sub_frame hn D a i),area_image_iso _ (D.region i).closed]
    exact area_image_iso _ D.shape.closed
  simp_rw [cast_mult]
  refine ⟨integrable_finsetSum _ (fun a _ => integrable a),?_⟩
  rw [integral_finsetSum _ (fun a _ => integrable a)]
  simp [eq,Group]

namespace Grouping
variable (A : Grouping D r)

def Row (u : Fin r → ℕ) : Prop := ∑ i, A.size i * u i = 2*n

private theorem row_ae (hn : 3 ≤ n) :
    ∀ᵐ z ∂volume.restrict (frame n 1), A.Row (fun i => mult D (A.rep i) z) := by
  filter_upwards [mult_sum_ae (by omega) D] with z hz
  rw [← Fintype.sum_fiberwise A.label] at hz
  have ht (i : Fin r) (j : {j // A.label j = i}) :
      mult D j.val z = mult D (A.rep i) z :=
    mult_same hn (A.same (j.property.trans (A.label_rep i).symm)) z
  simp_rw [ht] at hz
  simpa [Row,size] using hz

set_option maxHeartbeats 500000 in
/-- If a two-coordinate affine inequality holds strictly at the mean,
some integer row realizes that same strict inequality. -/
theorem somewhere_lt (hn : 3 ≤ n) (i j : Fin r) (a b t : ℝ)
    (h : (a+b)*(2*n:ℝ) < t*k) :
    ∃ u, A.Row u ∧ a*u i + b*u j < t := by
  let μ := volume.restrict (frame n 1)
  let _ : IsFiniteMeasure μ :=
    isFiniteMeasure_restrict.mpr (compact_frame (show 0 < n by omega)).measure_lt_top.ne
  by_contra! hnone
  have hle : (fun _ : ℂ => t) ≤ᵐ[μ]
      (fun z => a*mult D (A.rep i) z + b*mult D (A.rep j) z) := by
    filter_upwards [A.row_ae hn] with z hz
    exact hnone (fun j => mult D (A.rep j) z) hz
  obtain ⟨hi,ei⟩ := int_mult (by omega) D (A.rep i)
  obtain ⟨hj,ej⟩ := int_mult (by omega) D (A.rep j)
  have he := integral_mono_ae (integrable_const t) ((hi.const_mul a).add (hj.const_mul b)) hle
  simp only [Pi.add_apply] at he
  rw [integral_const,integral_add (hi.const_mul a) (hj.const_mul b),
    integral_const_mul,integral_const_mul,ei,ej,measureReal_restrict_apply MeasurableSet.univ,
    univ_inter,smul_eq_mul,frame_area D] at he
  have hp : 0 < volume.real D.P := ENNReal.toReal_pos
    (volume.measure_pos_of_nonempty_interior D.thick).ne' (region_compact D.shape).measure_lt_top.ne
  linarith only [he,mul_lt_mul_of_pos_right h hp]

end Grouping
end Poly.OrbitGroups
