module

public import Poly.HexStripSigns

@[expose] public section

/-! Endpoint jumps in any additive commutative group. The arguments
of HexPlaneTip, HexStripFlux and HexStripWeights only use integer
coefficients. Here they apply to the center, including its torsion. -/

noncomputable section
namespace Poly.HexStrip.Rows.Oct
open Set Hepta Complex Function

variable {p u v d : ℂ} {B : Type} [AddCommGroup B]

def flux (S : Set ℂ) (d : ℂ) (W : ℂ → B) : B := ∑ᶠ z : ℂ, tip S z d • W z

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

private theorem flux_along_pos (p : ℂ) (hu : u ≠ 0) (hv : 0 < height u v) (W : ℂ → B) :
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
  abel

private theorem flux_along (p : ℂ) (hu : u ≠ 0) (hv : height u v ≠ 0) (W : ℂ → B) :
    flux (para p u v) u W = (if 0 < height u v then 1 else -1 : ℤ) •
      (W (p+u) - W p - (W (p+u+v) - W (p+v))) := by
  rcases lt_or_gt_of_ne hv with h | h
  · rw [ite_eq_right h.not_gt,para_reverse,flux_along_pos _ hu (by rw [map_neg]; exact neg_pos.mpr h),
      show p+v+u+(-v) = p+u by abel,add_neg_cancel_right,show p+v+u = p+u+v by abel]
    rw [neg_smul,one_smul]
    abel
  · rw [ite_eq_left h,one_smul,flux_along_pos _ hu h]

theorem flux_main (p : ℂ) (hu : u ≠ 0) (hv : height u v ≠ 0) (hd : d ≠ 0)
    (h : height d u = 0) (W : ℂ → B) :
    flux (para p u v) d W =
      eps (height u v) • (W (p+u) - W p - (W (p+v+u) - W (p+v))) := by
  have e : flux (para p u v) d W = flux (para p u v) u W := by
    simp only [flux,tip_parallel (para_cell p hu hv).body hd hu h]
  rw [e,flux_along p hu hv,eps,add_right_comm p v u]

theorem flux_other (p : ℂ) (hu : u ≠ 0) (hv : height u v ≠ 0) (hd : d ≠ 0)
    (h : height d v = 0) (W : ℂ → B) :
    flux (para p u v) d W =
      eps (height u v) • (W (p+v+u) - W (p+u) - (W (p+v) - W p)) := by
  have vn : v ≠ 0 := by rintro rfl; exact hv (map_zero _)
  have e : flux (para p u v) d W = flux (para p u v) v W := by
    simp only [flux,tip_parallel (para_cell p hu hv).body hd vn h]
  rw [e,para_swap,eps]
  rcases lt_or_gt_of_ne hv with ha | ha
  · have hh : height (-v) u < 0 := swap_div (show 0 < height u (-v) by
      rw [map_neg]; exact neg_pos.mpr ha)
    rw [height_neg,neg_neg_iff_pos] at hh
    rw [flux_along_pos _ vn hh,ite_eq_right ha.not_gt,neg_smul,one_smul]
    abel
  · have hh : height v u < 0 := swap_div ha
    rw [flux_along _ vn hh.ne,ite_eq_right hh.not_gt,ite_eq_left ha,neg_smul,one_smul]
    abel

variable {n : ℕ} {ι : Type*}

theorem sum_flux [Fintype ι] (T : Paving n ι) (hd : d ≠ 0) (W : ℂ → B) :
    ∑ i, flux (T.tile i) d W = flux (frame n 1) d W := by
  have hr (i) := region_cell (T.cell i)
  have hs (i : ι) (_ : i ∈ Finset.univ) : HasFiniteSupport (fun z => tip (T.tile i) z d • W z) := by
    apply ((hr i).finite_tip hd).subset
    intro z hz
    exact fun he => hz (by simp only [show tip (T.tile i) z d = 0 from he, zero_smul])
  unfold flux
  rw [← finsum_sum_comm _ (fun z i => tip (T.tile i) z d • W z) hs]
  exact finsum_congr fun z => by rw [← Finset.sum_smul, sum_tip T.tile hr T.tiling.apart T.cover z hd]

theorem flux_sides (T : Paving (2*n) ι) (hn : 3 ≤ n) (i : Fin n) (W : ℂ → B) :
    flux (frame (2*n) 1) (edge i) W =
      (W (root (2*n)^(i.val+1)) - W (root (2*n)^i.val)) +
      (W (-(root (2*n)^(i.val+1))) - W (-(root (2*n)^i.val))) := by
  have hs (x : ℂ) : HasFiniteSupport (fun z => bit (z = x) • W z) := by
    apply (finite_singleton x).subset
    intro z hz
    exact show z = x from by_contra fun hn => hz (by simp [bit_false hn])
  have h (x : ℂ) : (∑ᶠ z, bit (z = x) • W z) = W x := by
    rw [finsum_eq_single _ x (fun _ hn => by simp [bit_false hn]), bit_true rfl, one_smul]
  let a := root (2*n)^i.val
  have ha : a^(2*n) = 1 := root_pow_n (by omega) i.val
  have hu : ‖a‖ = 1 := norm_eq_one_of_pow_eq_one ha (by omega)
  have hu' : ‖-a‖ = 1 := by rw [norm_neg,hu]
  have he : -edge i = dir (2*n) (-a) := by rw [dir,neg_mul]; rfl
  have h5 : 5 ≤ 2*n := by omega
  have hb := T.body (by omega)
  simp only [flux,tip_body hb _ (edge_ne hn i),he]
  simp only [show edge i = dir (2*n) a from rfl,
    frame_bottom h5 norm_one hu, frame_bottom h5 norm_one hu',
    (even_two_mul n).neg_pow,ha,one_pow,↓reduceIte,add_smul,sub_smul]
  rw [finsum_add_distrib ((hs _).fun_sub (hs _)) ((hs _).fun_sub (hs _)),
    finsum_sub_distrib (hs _) (hs _),finsum_sub_distrib (hs _) (hs _),h,h,h,h,neg_mul,pow_succ]

end Poly.HexStrip.Rows.Oct
