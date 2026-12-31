module

public import Poly.WindingBasic
public import Poly.Sector
public import Poly.Scaling

@[expose] public section

/-! The reference triangulation and orientation of an arbitrary regular
polygon. The complex scale includes the initial rotation. -/

noncomputable section
namespace Poly.Winding
open Set Hepta Complex

variable {n : ℕ} {s : ℂ}

theorem frame_fan (hn : 3 ≤ n) (hs : s ≠ 0) :
    Tiling (frame n s) (fun i : Fin n => tri 0 (s*root n^i.val) (s*root n^(i.val+1))) := by
  have h := (sector_tiling hn).homeo (Homeomorph.mulLeft₀ s hs)
  have he (i : Fin n) : Homeomorph.mulLeft₀ s hs '' sec n i =
      tri 0 (s*root n^i.val) (s*root n^(i.val+1)) := by
    change LinearMap.mulLeft ℝ s '' sec n i = _
    rw [sec,LinearMap.image_convexHull]
    simp [tri,image_insert_eq]
  simp_rw [he] at h
  rw [← scale_frame n hs]
  exact h

theorem fan_pos (hn : 3 ≤ n) (hs : s ≠ 0) (i : Fin n) :
    0 < det (s*root n^i.val) (s*root n^(i.val+1)) := by
  have he (p : ℂ) : det p (p*root n) = normSq p * (root n).im := by
    rw [det,normSq_apply,mul_re,mul_im]
    ring
  rw [pow_succ,← mul_assoc,he]
  exact mul_pos (normSq_pos.mpr (mul_ne_zero hs (pow_ne_zero _ (sec_root_ne n))))
    (sec_root_im_pos hn)

theorem fan_pos_zero (hn : 3 ≤ n) (hs : s ≠ 0) (i : Fin n) :
    0 < det (s*root n^i.val - 0) (s*root n^(i.val+1) - 0) := by
  simpa using fan_pos hn hs i

private theorem backwards (z p : ℂ) : edge z p 0 = -edge z 0 p := by
  have h (x : ℂ) : weight z (-p) x = weight z p x := by
    have he : (-p).re * det (-p) (z-x) = p.re * det p (z-x) := by
      simp only [det,neg_re,neg_im]
      ring
    rw [weight,weight,he]
  rw [edge,edge,zero_sub,sub_zero,h,h,neg_sub]

/-- The radial terms cancel before any certificate data is needed. -/
theorem fan_boundary (hn : 3 ≤ n) (s z : ℂ) :
    (∑ i : Fin n, (edge z 0 (s*root n^i.val) +
      edge z (s*root n^i.val) (s*root n^(i.val+1)) + edge z (s*root n^(i.val+1)) 0)) =
    ∑ i : Fin n, edge z (s*root n^i.val) (s*root n^(i.val+1)) := by
  let _ : NeZero n := ⟨by omega⟩
  have he (i : Fin n) : root n^(i+1).val = root n^(i.val+1) := by
    rw [Fin.val_add, Fin.val_one',Nat.mod_eq_of_lt (show 1 < n by omega)]
    simpa only [← (root_primitive (show 0 < n by omega)).eq_orderOf] using
      pow_mod_orderOf (root n) (i.val+1)
  have hr := Equiv.sum_comp (Equiv.addRight (1 : Fin n)) (fun i => edge z 0 (s*root n^i.val))
  change (∑ i : Fin n, edge z 0 (s*root n^(i+1).val)) = _ at hr
  simp_rw [he] at hr
  simp_rw [backwards]
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_neg_distrib,hr]
  abel

end Poly.Winding
