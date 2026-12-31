module

public import Poly.HexStripWord

@[expose] public section

/-! A shared sweep edge of successive parallelograms belongs to the
interior of the row except at its two endpoints. No third parallelogram
can touch an interior point. This separates true seams of a single strip
from contacts of different strips, including partial contacts. -/

noncomputable section
namespace Poly.HexStrip
open Hepta Set Filter Topology

namespace Seam
variable {p u v w : ℂ}

/-- Near a point in the relative interior of the base, a parallelogram
contains the entire inward half-neighborhood. -/
private theorem near (p : ℂ) (hu : u ≠ 0) (hv : height u v ≠ 0)
    {a : ℝ} (ha : a ∈ Ioo (0:ℝ) 1) :
    ∀ᶠ z in 𝓝 (p + a • u), 0 ≤ height u (z-p) / height u v → z ∈ para p u v := by
  let E := paraMap p hu hv
  have hp : E.symm (p + a • u) = (a,0) := by
    apply E.symm_apply_eq.mpr
    simp [E,paraMap_apply]
  have ht := E.symm.continuous.tendsto (p + a • u)
  rw [hp] at ht
  filter_upwards [ht.eventually ((isOpen_Ioo.prod isOpen_Iio).eventually_mem
    (show (a,(0:ℝ)) ∈ (Ioo (0:ℝ) 1 ×ˢ Iio 1) from ⟨ha,(zero_lt_one : (0:ℝ) < 1)⟩))]
      with z hz hh
  have he : p + (E.symm z).1 • u + (E.symm z).2 • v = z :=
    (paraMap_apply _ hu hv _).symm.trans (E.apply_symm_apply z)
  have h : height u (z-p) = (E.symm z).2 * height u v := by
    have h' := congrArg (height u) he
    simp only [map_add,map_smul,smul_eq_mul,height_self,mul_zero,add_zero] at h'
    rw [map_sub]
    linarith
  rw [h,mul_div_cancel_right₀ _ hv] at hh
  exact ⟨_,Ioo_subset_Icc_self hz.1,_,⟨hh,le_of_lt hz.2⟩,he.symm⟩

private theorem signs {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hp : polarity a = polarity b) : (0 < a ∧ 0 < b) ∨ (a < 0 ∧ b < 0) := by
  rcases lt_or_gt_of_ne ha with h|h <;> rcases lt_or_gt_of_ne hb with q|q
  · exact Or.inr ⟨h,q⟩
  · norm_num [polarity,h.not_gt,q] at hp
  · norm_num [polarity,h,q.not_gt] at hp
  · exact Or.inl ⟨h,q⟩

theorem interior_joint (p : ℂ) (hu : u ≠ 0) (hv : height u v ≠ 0) (hw : height u w ≠ 0)
    (hp : polarity (height u v) = polarity (height u w)) {a : ℝ} (ha : a ∈ Ioo (0:ℝ) 1) :
    p + v + a • u ∈ interior (para p u v ∪ para (p+v) u w) := by
  rw [para_reverse, mem_interior_iff_mem_nhds]
  filter_upwards [near (p+v) hu (show height u (-v) ≠ 0 by rwa [map_neg,neg_ne_zero]) ha,
    near (p+v) hu hw ha] with z h₁ h₂
  rw [map_neg] at h₁
  rcases signs hv hw hp with ⟨h,q⟩|⟨h,q⟩ <;>
    rcases le_total 0 (height u (z-(p+v))) with h'|h'
  · exact Or.inr (h₂ (div_nonneg h' q.le))
  · exact Or.inl (h₁ (div_nonneg_of_nonpos h' (neg_nonpos.mpr h.le)))
  · exact Or.inl (h₁ (div_nonneg h' (neg_nonneg.mpr h.le)))
  · exact Or.inr (h₂ (div_nonneg_of_nonpos h' q.le))

theorem shared (hv : height u v ≠ 0) (hw : height u w ≠ 0)
    (hp : polarity (height u v) = polarity (height u w)) {z : ℂ}
    (hz : z ∈ para p u v) (hz' : z ∈ para (p+v) u w) :
    ∃ a ∈ Icc (0:ℝ) 1, z = p + v + a • u := by
  obtain ⟨a,ha,b,hb,rfl⟩ := hz
  obtain ⟨c,hc,d,hd,he⟩ := hz'
  have h := congrArg (height u) he
  simp only [map_add,map_smul,smul_eq_mul,height_self,mul_zero,add_zero] at h
  have h0 : d = 0 := by
    rcases signs hv hw hp with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
    · apply (mul_eq_zero.mp (show d * height u w = 0 by
        linarith [mul_nonneg hd.1 h₂.le,mul_le_of_le_one_left h₁.le hb.2])).resolve_right hw
    · apply (mul_eq_zero.mp (show d * height u w = 0 by
        linarith [mul_nonpos_of_nonneg_of_nonpos hd.1 h₂.le,
          mul_le_mul_of_nonpos_right hb.2 h₁.le])).resolve_right hw
  subst d
  rw [zero_smul,add_zero] at he
  exact ⟨c,hc,he⟩

end Seam
end Poly.HexStrip
