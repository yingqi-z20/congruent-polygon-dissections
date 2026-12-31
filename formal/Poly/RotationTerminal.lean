module

public import Poly.RotationSix

@[expose] public section

/-! For one hand the angular record starts with a negative unit at
zero. Its last nonzero entry is a positive unit at an angle strictly
smaller than the full corner angle. -/

noncomputable section
namespace Poly.Rotation
open Set Hepta Complex Filter Function TipSweep
open scoped Real Topology

variable {n k : ℕ} {D : Dissection n k} {P : Set ℂ} {c : ℂ} {w t : ℝ}

theorem half_start (hn : 5 ≤ n) (hp : Region P) (hs : P ⊆ frame n 1) :
    half P 1 (base n) 0 = -1 ∨ half P 1 (base n) 0 = 0 := by
  have hd := base_ne hn
  have hy : height (dir n ((root n)⁻¹)) (-base n) < 0 := by
    have he := ray_prev hn 0
    rw [ray_zero,zero_add] at he
    rw [map_neg,he,neg_lt_zero]
    exact root_up hn
  have he : ¬ Touch P 1 (base n) (-(base n*I)) := by
    intro hh
    obtain ⟨z,hz,h⟩ := (right_side hd).mp (hh.side (right_ne hd))
    exact h.not_ge (forward hn _ (hs hz))
  rw [half,ite_eq_left (show (0:ℝ) ∈ Ico (0:ℝ) π from ⟨le_rfl,Real.pi_pos⟩),
    cis_zero,one_mul,tip,no_jump hp.closed (fun _ hx => prev_low hn _ (hs hx)) hy,add_zero,
    jump,bit_false he,sub_zero]
  by_cases ht : Touch P 1 (base n) (base n*I)
  · exact .inl (by rw [bit_true ht])
  exact .inr (by rw [bit_false ht,neg_zero])

private theorem state_bit (hn : 5 ≤ n) (hp : Region P) (hs : P ⊆ frame n 1)
    (ht : t ∈ Ioo (0:ℝ) π) :
    state P 1 (base n) (Circle.exp t) = -bit (Touch P 1 (ray n t) (ray n t*I)) := by
  have hy : height (base n) (cis t * (-base n)) < 0 := by
    rw [mul_neg,map_neg,neg_lt_zero]
    exact height_ray hn ht
  have he (v) : ¬ Touch P 1 (cis t*(-base n)) v :=
    fun h => hy.not_ge (low_ray (P := P) (fun _ hz => forward hn _ (hs hz)) (h.ray hp.closed))
  change -(bit (Touch P 1 (ray n t) (ray n t*I)) +
    bit (Touch P 1 (cis t * -base n) (cis t * -base n * I))) = _
  rw [bit_false (he _),add_zero]

private theorem upper_state (hn : 5 ≤ n) (hp : Region P) (hs : P ⊆ frame n 1)
    (ht : t ∈ Ioo (beta n) π) : state P 1 (base n) (Circle.exp t) = 0 := by
  have hh : height (dir n ((root n)⁻¹)) (ray n t) < 0 := by
    rw [ray_prev hn,show t+step n = (t+step n-π)+π by ring,cis_add_pi,neg_im,neg_lt_zero]
    apply im_cis_pos
    unfold beta at ht
    exact ⟨by linarith [ht.1],by linarith [ht.2,(sec_step_bounds (by omega : 3 ≤ n)).2]⟩
  have he (v) : ¬ Touch P 1 (ray n t) v :=
    fun h => hh.not_ge (low_ray (P := P) (fun _ hz => prev_low hn _ (hs hz)) (h.ray hp.closed))
  rw [state_bit hn hp hs ⟨(beta_pos hn).trans ht.1,ht.2⟩,bit_false (he _),neg_zero]

private theorem last_pos (hn : 5 ≤ n) (hp : Region P) (hs : P ⊆ frame n 1)
    (ht : t ∈ Ioo (0:ℝ) (beta n)) (he : half P 1 (base n) t ≠ 0)
    (hl : ∀ x, t < x → half P 1 (base n) x = 0) : half P 1 (base n) t = 1 := by
  let S (x : ℝ) := state P 1 (base n) (Circle.exp x)
  have hb := (beta_bounds hn).2.2
  have ht' := ht.2.trans hb
  have hd := base_ne hn
  have hc : ContinuousOn S (Ioo t π) := by
    intro x hx
    have hh := hl x hx.1
    rw [half,ite_eq_left (show x ∈ Ico (0:ℝ) π from ⟨(ht.1.trans hx.1).le,hx.2⟩)] at hh
    have h₁ := left_state hp 1 hd x
    rw [show tip P 1 (↑(Circle.exp x)*base n) = 0 from hh,sub_zero] at h₁
    have h₂ := right_state hp 1 hd x
    have ha : ∀ᶠ y in 𝓝 x, S y = S x := by
      filter_upwards [eventually_nhdsWithin_iff.mp h₁,eventually_nhdsWithin_iff.mp h₂] with y hy hy'
      rcases lt_trichotomy y x with h|h|h
      · exact hy h
      · exact congrArg S h
      exact hy' h
    exact (ContinuousAt.congr_of_eventuallyEq (continuousAt_const (y := S x)) ha).continuousWithinAt

  have hz : S t = 0 := by
    obtain ⟨x,hx,hx'⟩ := ((right_state hp 1 hd t).and (Ioo_mem_nhdsGT ht')).exists
    obtain ⟨y,hy⟩ := exists_between hb
    exact (Eq.symm hx).trans ((isPreconnected_Ioo.constant hc hx' ⟨ht.2.trans hy.1,hy.2⟩).trans
      (upper_state hn hp hs hy))
  obtain ⟨x,hx,hx'⟩ := ((left_state hp 1 hd t).and (Ioo_mem_nhdsLT ht.1)).exists
  have hm := state_bit hn hp hs (show x ∈ Ioo (0:ℝ) π from ⟨hx'.1,hx'.2.trans ht'⟩)
  have hh : tip P 1 (↑(Circle.exp t)*base n) = half P 1 (base n) t := by
    rw [half,ite_eq_left (show t ∈ Ico (0:ℝ) π from ⟨ht.1.le,ht'⟩)]; rfl
  rw [hm,show state P 1 (base n) (Circle.exp t) = 0 from hz,hh,zero_sub,neg_inj] at hx
  by_cases ha : Touch P 1 (ray n x) (ray n x*I)
  · exact hx.symm.trans (bit_true ha)
  exact (he (hx.symm.trans (bit_false ha))).elim

structure Terminal (n : ℕ) (P : Set ℂ) (m : ℝ) : Prop where
  range : m ∈ Ioo (0:ℝ) (beta n)
  first : half P 1 (base n) 0 = -1
  last : half P 1 (base n) m = 1
  outside : ∀ t, t < 0 ∨ m < t → half P 1 (base n) t = 0

theorem terminal_of_start (hn : 5 ≤ n) (hp : Region P) (hs : P ⊆ frame n 1)
    (h₀ : half P 1 (base n) 0 = -1) (hβ : half P 1 (base n) (beta n) = 0) :
    ∃ m, Terminal n P m := by
  let f := half P 1 (base n)
  have hne : f 0 ≠ 0 := h₀.trans_ne (by decide)
  obtain ⟨m,hm,hmax⟩ := exists_max_image (support f) id (half_finite hp (base_ne hn) 1) ⟨0,hne⟩
  have hr := half_supported hn hp.closed hs hm
  have hr' : m < beta n := hr.2.lt_of_ne (fun he => hm (he ▸ hβ))
  have ho (x) (hx : x < 0 ∨ m < x) : f x = 0 := by
    by_contra h
    exact hx.elim (fun h' => h'.not_ge (half_range h).1) (fun h' => h'.not_ge (hmax _ h))
  have hp' : 0 < m := by
    apply hr.1.lt_of_ne
    intro he
    have hh : (∑ᶠ x, f x) = f 0 := finsum_eq_single _ _ (fun x hx => ho x (by
      rcases hx.lt_or_gt with h | h
      · exact .inl h
      exact .inr (he ▸ h)))
    exact hne (hh.symm.trans (half_total hp (base_ne hn) _))
  exact ⟨m,⟨hp',hr'⟩,h₀,last_pos hn hp hs ⟨hp',hr'⟩ hm (fun x hx => ho x (.inr hx)),ho⟩

namespace Views
variable (V : Views D c w)

theorem terminal (hn : 5 ≤ n) (hk : 3 ≤ k) :
    ∃ s m, Terminal n (hand s V.tile) m := by
  have hp (s) := hand_region s V.tile_region
  have hs (s) := half_start hn (hp s) (V.hand_sub s)
  have he := V.corner_tips hn hk (base_ne hn)
  have hh (s) : half (hand s V.tile) 1 (base n) 0 = tip (hand s V.tile) 1 (base n) := by
    rw [half,ite_eq_left (show (0:ℝ) ∈ Ico (0:ℝ) π from ⟨le_rfl,Real.pi_pos⟩),cis_zero,one_mul]
  have hleft := horizontal_frame hn 0
  rw [line_zero] at hleft
  rw [← hh,← hh,hleft] at he
  rw [bit_false (zero_ne_one : (0:ℝ) ≠ 1),bit_true rfl,zero_sub] at he
  have hb (s : Bool) : half (hand (!s) V.tile) 1 (base n) (beta n) =
      -half (hand s V.tile) 1 (base n) 0 := by
    rw [hand_flip,half_mirror hn (hp s) (V.hand_sub s),sub_self]
  rcases hs false with h | h
  · refine ⟨false,terminal_of_start hn (hp _) (V.hand_sub _) h ?_⟩
    change half (hand (!true) V.tile) _ _ _ = _
    rw [hb]; omega
  refine ⟨true,terminal_of_start hn (hp _) (V.hand_sub _) (by omega) ?_⟩
  change half (hand (!false) V.tile) _ _ _ = _
  rw [hb,h,neg_zero]

end Views
end Poly.Rotation
