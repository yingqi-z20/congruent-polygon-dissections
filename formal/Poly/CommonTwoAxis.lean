module

public import Poly.CommonAxis
public import Poly.DiameterMotion

@[expose] public section

/-! The local obstruction needed for two centres. A half-turn carrying
one end of a diameter to the other cannot send an entire neighbourhood
of the first end into a regular polygon with odd side count. -/

noncomputable section
namespace Poly.TwoCenters
open Set Hepta Complex Filter Common
open scoped ComplexConjugate Topology
variable {n : ℕ} {v w : ℂ}

theorem no_antipodes (ho : Odd n) (hv : v ∈ crown n 1) (hw : w ∈ crown n 1) :
    w + v ≠ 0 := by
  intro he
  have hp : w^n = 1 := Eq.trans hw (one_pow n)
  rw [eq_neg_of_add_eq_zero_left he, ho.neg_pow, show v^n = 1 from Eq.trans hv (one_pow n)] at hp
  norm_num at hp

private theorem conj_prod (hn : 0 < n) (hv : v ∈ crown n 1) : v * conj v = 1 := by
  rw [mul_conj, ← Complex.sq_norm, crown_unit hn norm_one hv]
  simp

theorem swap_axis (ho : Odd n) (hv : v ∈ crown n 1) (hw : w ∈ crown n 1) :
    axis (w + v) (no_antipodes ho hv hw) w = v := by
  rw [axis_apply, div_mul_eq_mul_div, div_eq_iff (conj_ne (no_antipodes ho hv hw)), map_add]
  linear_combination conj_prod ho.pos hw - conj_prod ho.pos hv

theorem not_radial (ho : Odd n) (hv : v ∈ crown n 1) (hw : w ∈ crown n 1)
    (hne : w ≠ v) : axis v (crown_ne hv ho.pos one_ne_zero) w ≠ w := by
  intro he
  rw [axis_apply, div_mul_eq_mul_div, div_eq_iff (conj_ne (crown_ne hv ho.pos one_ne_zero))] at he
  have hs : w ^ 2 = v ^ 2 := by
    linear_combination -v * w * he + v ^ 2 * conj_prod ho.pos hw - w ^ 2 * conj_prod ho.pos hv
  exact no_antipodes ho hv hw (eq_neg_iff_add_eq_zero.mp
    ((sq_eq_sq_iff_eq_or_eq_neg.mp hs).resolve_left hne))

/-- The perpendicular bisector is a mother symmetry. Composing it with
the half-turn yields a reflection in the diameter line. With v fixed,
w and its radial mirror at v are distinct farthest vertices, so the
tangent obstruction applies to any positive length of the ray between them. -/
theorem no_local_turn (hn : 3 ≤ n) (ho : Odd n) (hw : w ∈ crown n 1)
    (hv : v ∈ crown n 1) (hm : dist w v = Metric.diam (frame n 1)) :
    ¬ ∀ᶠ z in 𝓝 w, z ∈ frame n 1 → w + v - z ∈ frame n 1 := by
  intro h
  have hne : w ≠ v := dist_pos.mp (hm.symm ▸ frame_diam_pos (by omega : 1 < n))
  have ha : Far n v w := by
    refine ⟨hw, fun z hz => ?_⟩
    rw [← dist_eq_norm, ← dist_eq_norm, hm]
    exact Metric.dist_le_diam_of_mem (frame_bounded ho.pos)
      (subset_convexHull ℝ _ hz) (subset_convexHull ℝ _ hv)
  have hv0 := crown_ne hv ho.pos one_ne_zero
  let b := axis v hv0 w
  have hb : Far n v b := ha.transport ho.pos _ (axis_self hv0)
    (image_subset_iff.mp (vertex_axis ho.pos hv).subset ha.mem)
  let S := axis (w + v) (no_antipodes ho hv hw)
  have hsw : S w = v := swap_axis ho hv hw
  have hsv : S v = w := by rw [← hsw]; exact axis_twice _ _
  have hs : S '' frame n 1 = frame n 1 := crown_motion ho.pos _ (axis_zero _) hw (hsw ▸ hv)
  let R := (chordTurn w v).trans S
  have hw' : R w = w := by simp [R, hsv]
  have hv' : R v = v := by simp [R, hsw]
  have ht0 : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), t < 1 := nhdsWithin_le_nhds (gt_mem_nhds zero_lt_one)
  obtain ⟨t, ht, ht', hlocal⟩ := (eventually_mem_nhdsWithin.and
    (ht0.and ((tend_line w (b - w)).eventually h))).exists
  have hz := (convex_convexHull ℝ _).add_smul_sub_mem ha.mem hb.mem
    (show t ∈ Icc (0 : ℝ) 1 from ⟨le_of_lt ht, ht'.le⟩)
  have hre := ha.tangent hb hn hv0 (not_radial ho hv hw hne) hv' hw' ht
    (image_subset_iff.mp hs.subset (hlocal hz))
  have he : R 0 = 0 := by rw [hre]; rfl
  rw [show R 0 = S (w + v) by simp [R], show S (w + v) = w + v from axis_self _] at he
  exact no_antipodes ho hv hw he

end Poly.TwoCenters
