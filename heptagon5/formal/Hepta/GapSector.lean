module
public import Hepta.GapChord

@[expose] public section
noncomputable section
namespace Hepta.Gap
open Complex
open scoped ComplexConjugate

open Real (pi)
open Q42

theorem short_cone {z : ℂ} (hz : z≠0) {x y : ℝ}
    (hx : 0<x) (hx' : x<1) (hy : 0<y) (hy' : y<1)
    (ha : 1+((tick x:ℂ)-1)*z ∈ frame 7 1) (hb : 1+((tick y:ℂ)-1)*z ∈ frame 7 1) :
    7*y ≤ 7*x+5 := by
  have h₀ := inward hx hx' ha
  have h₁ := inward hy hy' hb
  have h₂ := (neg_le_abs _).trans (abs_re_le_norm ((ray y+ray x)*(I*z)))
  rw [norm_mul,add_mul,add_re] at h₂
  have he : 2*|(root 42^3).im| ≤ ‖ray y+ray x‖ := by
    apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr (mul_ne_zero I_ne_zero hz))
    linarith only [h₀,h₁,h₂]
  have hu := pow_le_pow_left₀ (by positivity) he 2
  rw [mul_pow,show (2:ℝ)^2=4 by norm_num,side_sin,pair_norm] at hu
  by_contra! hn
  have ht : Real.cos ((y-x)*pi)<Real.cos (5/7*pi) :=
    Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity)
      (mul_le_of_le_one_left Real.pi_pos.le (by linarith))
      (mul_lt_mul_of_pos_right (by linarith) Real.pi_pos)
  linarith

def val (a : Circle) := Classical.choose (tick_in a)

theorem val_range (a : Circle) : 0≤val a ∧ val a<1 ∧ tick (val a)=a :=
  Classical.choose_spec (tick_in a)

theorem tick_unique {x y : ℝ} (hx : 0≤x) (hx' : x<1) (hy : 0≤y) (hy' : y<1)
    (he : tick x=tick y) : x=y := by
  obtain ⟨k,hk⟩ := tick_iff.mp (show tick (x-y)=1 by rw [tick_sub,he,div_self'])
  have ha : (-1:ℤ)<k := by exact_mod_cast (show (-1:ℝ)<k by linarith)
  have hb : k<(1:ℤ) := by exact_mod_cast (show (k:ℝ)<1 by linarith)
  have hc : k=0 := by omega
  rw [hc,Int.cast_zero] at hk
  exact sub_eq_zero.mp hk

theorem val_tick {x : ℝ} (hx : 0≤x) (hu : x<1) : val (tick x)=x :=
  tick_unique (val_range _).1 (val_range _).2.1 hx hu (val_range _).2.2

def vacant (J : Circle → Prop) (s : ℝ) : Prop :=
  ∀ x : ℝ, 0<x → x<1 → J (tick x) → s≤7*x ∧ 7*x≤s+5

theorem sector {n : ℕ} [NeZero n] (J : Circle → Prop)
    (hd : ∀ d, J d → d^n=1) {z : ℂ} (hz : z≠0)
    (hp : ∀ d, J d → 1+((d:ℂ)-1)*z∈frame 7 1) :
    ∃ s, 0<s ∧ s<2 ∧ vacant J s := by
  classical
  let U := Finset.univ.filter (fun i : Cycle n => J i.val ∧ i.val≠1)
  let V := U.image (fun i => val i.val)
  have hv (t : ℝ) : t∈V ↔ 0<t ∧ t<1 ∧ J (tick t) := by
    constructor
    · intro ht
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp ht
      obtain ⟨_,hi,hn⟩ := Finset.mem_filter.mp hi
      obtain ⟨hl,hu,he⟩ := val_range i.val
      refine ⟨hl.lt_of_ne (fun h => hn ?_),hu,by rwa [he]⟩
      rw [← he,← h,tick_zero]
    rintro ⟨hl,hu,hj⟩
    exact Finset.mem_image.mpr ⟨⟨tick t,hd _ hj⟩,Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,hj,tick_unit hl hu⟩,val_tick hl.le hu⟩
  by_cases hu : V.Nonempty
  · let l := V.min' hu
    let r := V.max' hu
    obtain ⟨hl,hl',he⟩ := (hv l).mp (V.min'_mem hu)
    obtain ⟨hr,hr',hf⟩ := (hv r).mp (V.max'_mem hu)
    have hh := short_cone hz hl hl' hr hr' (hp _ he) (hp _ hf)
    refine ⟨(max 0 (7*r-5)+min 2 (7*l))/2,?_,?_,?_⟩
    · have := lt_min (by norm_num : (0:ℝ)<2) (show 0<7*l by linarith)
      linarith [le_max_left (0:ℝ) (7*r-5)]
    · have := max_lt (by norm_num : (0:ℝ)<2) (show 7*r-5<2 by linarith)
      linarith [min_le_left (2:ℝ) (7*l)]
    intro x hx hx' hh'
    have ht := (hv x).mpr ⟨hx,hx',hh'⟩
    have ha : l≤x := V.min'_le _ ht
    have hb : x≤r := V.le_max' _ ht
    constructor
    · have := max_le (by linarith : 0≤7*l) (show 7*r-5≤7*l by linarith)
      linarith [min_le_right (2:ℝ) (7*l)]
    have := le_min (by linarith : 7*r-5≤2) (show 7*r-5≤7*l by linarith)
    linarith [le_max_right (0:ℝ) (7*r-5)]
  exact ⟨1,by norm_num,by norm_num,fun x hx hx' he => (hu ⟨x,(hv x).mpr ⟨hx,hx',he⟩⟩).elim⟩

end Hepta.Gap

