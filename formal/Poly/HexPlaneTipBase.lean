module

public import Poly.HexPlaneFlux

@[expose] public section

/-! Parallelogram faces and the effect of rescaling a direction on endpoint jumps. -/

noncomputable section
namespace Poly.HexStrip
open Set Hepta Complex

variable {p u v d : ℂ} {C : Set ℂ}

private theorem ray_scale {r : ℝ} (hr : 0 < r) (C : Set ℂ) (z d : ℂ) :
    Ray C z (r • d) ↔ Ray C z d := by
  constructor
  · rintro ⟨hz,t,ht,hw⟩
    exact ⟨hz,t*r,mul_pos ht hr,by rwa [mul_smul]⟩
  · rintro ⟨hz,t,ht,hw⟩
    exact ⟨hz,t/r,div_pos ht hr,by rwa [smul_smul,div_mul_cancel₀ _ hr.ne']⟩

private theorem low_scale {r : ℝ} (hr : 0 < r) (C : Set ℂ) (z d : ℂ) :
    Low C z (r • d) ↔ Low C z d := by
  have h (x : ℂ) : height (r • d) x = height d x / r := by
    change (x / (r • d)).im = (x / d).im / r
    rw [Complex.real_smul, mul_comm, ← div_div, Complex.div_ofReal_im]
  simp only [Low, h, div_le_div_iff_of_pos_right hr]

private theorem bottom_scale {r : ℝ} (hr : 0 < r) (C : Set ℂ) (z d : ℂ) :
    bottom C z (r • d) = bottom C z d := by
  rw [bottom, ← smul_neg, ray_scale hr, ray_scale hr, low_scale hr, bottom]

theorem tip_scale (hc : Body C) (hd : d ≠ 0) (z : ℂ) {r : ℝ} (hr : r ≠ 0) :
    tip C z (r • d) = tip C z d := by
  rw [tip_body hc _ (smul_ne_zero hr hd), tip_body hc _ hd]
  rcases lt_or_gt_of_ne hr with h | h
  · have h' := neg_pos.mpr h
    rw [← neg_smul, bottom_scale h', ← neg_neg (r • d), ← neg_smul,
      ← smul_neg, bottom_scale h', add_comm]
  · rw [← smul_neg, bottom_scale h, bottom_scale h]

theorem tip_parallel (hc : Body C) (hd : d ≠ 0) (hu : u ≠ 0) (he : height d u = 0)
    (z : ℂ) : tip C z d = tip C z u := by
  obtain ⟨r,hr⟩ := (height_eq hd).mp (show height d u = height d 0 by rw [map_zero,he])
  rw [zero_add] at hr
  have h : r ≠ 0 := fun e => hu (by rw [hr,e,zero_smul])
  rw [hr,tip_scale hc hd z h]

theorem para_swap (p u v : ℂ) : para p u v = para p v u := by
  ext z
  constructor <;> rintro ⟨a,ha,b,hb,rfl⟩ <;> exact ⟨b,hb,a,ha,by abel⟩

theorem para_reverse (p u v : ℂ) : para p u v = para (p+v) u (-v) := by
  ext z
  constructor <;> rintro ⟨a,ha,b,hb,rfl⟩ <;>
    refine ⟨a,ha,1-b,⟨by linarith [hb.2],by linarith [hb.1]⟩,?_⟩ <;>
    rw [sub_smul,one_smul] <;> simp only [smul_neg] <;> abel

theorem para_opposite (p u v : ℂ) : para p u v = para (p+u+v) (-u) (-v) := by
  rw [para_swap p u v,para_reverse p v u,para_swap (p+u) v (-u),para_reverse (p+u) (-u) v]

/-- A direction parallel to neither side has a unique minimizing corner.
Comparing the two crossed combinations of hypothetical minimizing points
forces both of their coordinates to agree. -/
theorem para_no_face (p z : ℂ) (hu : height d u ≠ 0) (hv : height d v ≠ 0) :
    ¬ Face (para p u v) z d := by
  rintro ⟨⟨a,ha,b,hb,rfl⟩,hl,_,⟨c,hc,e,he,rfl⟩,hne,h⟩
  have hx := hl _ (show p + a • u + e • v ∈ para p u v from ⟨a,ha,e,he,rfl⟩)
  have hy := hl _ (show p + c • u + b • v ∈ para p u v from ⟨c,hc,b,hb,rfl⟩)
  simp only [map_add, map_smul, smul_eq_mul] at h hx hy
  have h₁ : c = a := mul_right_cancel₀ hu (by linarith)
  have h₂ : e = b := mul_right_cancel₀ hv (by linarith)
  exact hne (by rw [h₁,h₂])

theorem para_tip_zero (hc : Body (para p u v)) (hd : d ≠ 0)
    (hu : height d u ≠ 0) (hv : height d v ≠ 0) (z : ℂ) : tip (para p u v) z d = 0 := by
  have aux {w : ℂ} (hw : w ≠ 0) (h₁ : height w u ≠ 0) (h₂ : height w v ≠ 0) :
      bottom (para p u v) z w = 0 :=
    by_contra fun h => para_no_face _ z h₁ h₂ (bottom_face hw h)
  rw [tip_body hc z hd,aux hd hu hv,aux (neg_ne_zero.mpr hd)
    (by simpa using hu) (by simpa using hv),add_zero]

end Poly.HexStrip
