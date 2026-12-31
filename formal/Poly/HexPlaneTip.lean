module

public import Poly.HexPlaneTipBase
public import Poly.HexStripPara

@[expose] public section

/-! Weighted endpoint jumps of a parallelogram. Only directions parallel to
one of the two sides contribute, with opposite signs for the two sides. -/

noncomputable section
namespace Poly.HexStrip
open Set Hepta Complex Function

variable {p u v d : ℂ}

private theorem para_bottom (p z : ℂ) (hu : u ≠ 0) (hv : 0 < height u v) :
    bottom (para p u v) z u = bit (z = p+u) - bit (z = p) := by
  refine bottom_segment hu (para_vertices p u v).1 ?_ (para_vertices p u v).2.1 ?_ z
  · rintro _ ⟨a,ha,b,hb,rfl⟩
    simp only [map_add,map_smul,height_self,mul_zero,add_zero,smul_eq_mul]
    exact le_add_of_nonneg_right (mul_nonneg hb.1 hv.le)
  · rintro _ ⟨a,ha,b,hb,rfl⟩ he
    simp only [map_add,map_smul,height_self,mul_zero,add_zero,smul_eq_mul] at he
    have : b = 0 := (mul_eq_zero.mp (by linarith : b*height u v = 0)).resolve_right hv.ne'
    subst b
    rw [zero_smul,add_zero,segment_eq_image',add_sub_cancel_left]
    exact ⟨a,ha,rfl⟩

private theorem flux_along_pos (p : ℂ) (hu : u ≠ 0) (hv : 0 < height u v) (W : ℂ → ℝ) :
    flux (para p u v) u W = W (p+u) - W p - (W (p+u+v) - W (p+v)) := by
  have ho (z : ℂ) : bottom (para p u v) z (-u) = bit (z=p+v) - bit (z=p+u+v) := by
    rw [para_opposite, para_bottom _ _ (neg_ne_zero.mpr hu) (by simpa using hv),
      show p+u+v + -u = p+v by abel]
  have hs (x : ℂ) : HasFiniteSupport (fun z => bit (z = x) • W z) := by
    apply (finite_singleton x).subset
    intro z hz
    exact show z = x from by_contra fun hn => hz (by simp [bit_false hn])
  have h (x : ℂ) : (∑ᶠ z, bit (z = x) • W z) = W x := by
    rw [finsum_eq_single _ x (fun _ hn => by simp [bit_false hn]), bit_true rfl, one_smul]
  simp only [flux,tip_body (para_cell p hu hv.ne').body _ hu,para_bottom p _ hu hv,
    ho,add_smul,sub_smul]
  rw [finsum_add_distrib ((hs _).fun_sub (hs _)) ((hs _).fun_sub (hs _)),
    finsum_sub_distrib (hs _) (hs _),finsum_sub_distrib (hs _) (hs _),h,h,h,h]
  ring1

private theorem flux_along (p : ℂ) (hu : u ≠ 0) (hv : height u v ≠ 0) (W : ℂ → ℝ) :
    flux (para p u v) u W = (if 0 < height u v then 1 else -1 : ℝ) *
      (W (p+u) - W p - (W (p+u+v) - W (p+v))) := by
  rcases lt_or_gt_of_ne hv with h | h
  · rw [ite_eq_right h.not_gt,para_reverse,flux_along_pos _ hu (by rw [map_neg]; exact neg_pos.mpr h),
      show p+v+u+(-v) = p+u by abel,add_neg_cancel_right,show p+v+u = p+u+v by abel]
    ring1
  · rw [ite_eq_left h,one_mul,flux_along_pos _ hu h]

theorem flux_para {p u v d : ℂ} (hu : u ≠ 0) (hv : height u v ≠ 0) (hd : d ≠ 0) (W : ℂ → ℝ) :
    flux (para p u v) d W =
      (if height d u = 0 ∨ height d v = 0 then
        (if 0 < height u v then 1 else -1 : ℝ) * (if height d u = 0 then 1 else -1 : ℝ) *
          (W (p+u) - W p - (W (p+u+v) - W (p+v))) else 0) := by
  have hb := (para_cell p hu hv).body
  by_cases h : height d u = 0
  · have e : flux (para p u v) d W = flux (para p u v) u W := by
      simp only [flux,tip_parallel hb hd hu h]
    rw [e,flux_along _ hu hv,ite_eq_left (Or.inl h),ite_eq_left h,mul_one]
  by_cases h' : height d v = 0
  · have vn : v ≠ 0 := by rintro rfl; exact hv (map_zero _)
    have e : flux (para p u v) d W = flux (para p u v) v W := by
      simp only [flux,tip_parallel hb hd vn h']
    rw [e,para_swap,ite_eq_left (Or.inr h'),ite_eq_right h]
    rcases lt_or_gt_of_ne hv with ha | ha
    · have hh : height (-v) u < 0 := swap_div (show 0 < height u (-v) by
        rw [map_neg]; exact neg_pos.mpr ha)
      rw [height_neg,neg_neg_iff_pos] at hh
      rw [flux_along_pos _ vn hh,ite_eq_right ha.not_gt,show p+v+u = p+u+v by abel]
      ring1
    · have hh : height v u < 0 := swap_div ha
      rw [flux_along _ vn hh.ne,ite_eq_right hh.not_gt,ite_eq_left ha,show p+v+u = p+u+v by abel]
      ring1
  · simp [flux,para_tip_zero hb hd h h',h,h']

end Poly.HexStrip
