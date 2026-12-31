module

public import Poly.RotationProbe

@[expose] public section

/-! Two oblique endpoint records on a side. They use the directions of
its successor and its predecessor. Reflection exchanges them, reversing
both the parameter and the signs. -/

noncomputable section
namespace Poly.Rotation
open Set Hepta Complex Function
open scoped ComplexConjugate

variable {n : ℕ} {P : Set ℂ} {a : ℂ} {w : ℝ}

theorem line_mul (n : ℕ) (a : ℂ) (x : ℝ) : line n a x = a * line n 1 x := by
  simp only [line,dir,real_smul]
  ring

theorem dir_mul (n : ℕ) (a : ℂ) : dir n a = a * dir n 1 := by rw [dir,dir,one_mul]

theorem adj_mul (n : ℕ) (a : ℂ) (b : Bool) :
    adj n b (dir n a) = a * adj n b (dir n 1) := by
  rw [dir_mul n a,adj,adj,mul_assoc]

theorem line_mirror (n : ℕ) (x : ℝ) :
    root n * conj (line n 1 x) = line n 1 (1-x) := by
  simp only [line,dir,real_smul,map_add,map_mul,map_one,map_sub,conj_ofReal,conj_root,
    ofReal_sub,ofReal_one]
  have hr := sec_root_ne n
  field_simp
  ring

theorem adj_mirror (n : ℕ) (b : Bool) :
    root n * conj (adj n b (dir n 1)) = -adj n (!b) (dir n 1) := by
  have hr := sec_root_ne n
  cases b <;> simp [adj,dir,conj_root] <;> field_simp <;> ring

theorem mirror_profile (hn : 0 < n) (hp : Symmetric n 0 P) (b : Bool) (x : ℝ) :
    tip (Hepta.flip P) (line n 1 x) (adj n b (dir n 1)) =
      -tip P (line n 1 (1-x)) (adj n (!b) (dir n 1)) := by
  rw [tip_flip,← tip_rotate hn hp (root_mem hn),line_mirror,adj_mirror,tip_neg]

theorem frame_symmetric (hn : 0 < n) : Symmetric n 0 (frame n 1) := by
  intro q hq x hx
  let u : Circle := ⟨q,by
    change q ∈ Metric.sphere (0 : ℂ) 1
    rw [Metric.mem_sphere,dist_zero_right]
    exact crown_unit hn norm_one hq⟩
  have hm : q*x ∈ turn u (frame n 1) := ⟨x,hx,rfl⟩
  rw [turn_frame] at hm
  have he : frame n u = frame n 1 := by
    unfold frame crown
    simp only [show (u:ℂ)^n = 1^n from hq]
  rwa [sub_zero,zero_add,← he]

private theorem outer_zero (hn : 5 ≤ n) :
    tip (frame n 1) 1 (dir n (root n)) = 0 := by
  have hr := sec_root_ne n
  have hu : ‖root n‖ = 1 := cis_norm _
  have h₁ : (1:ℂ) ≠ root n := fun h => (root_up hn).ne' (by rw [← h,one_im])
  have h₂ : (1:ℂ) ≠ -root n := by
    intro h
    have he := congrArg im h
    rw [one_im,neg_im] at he
    linarith [root_up hn]
  have hpos : 0 < (root n*root n).im := by
    have he := (bend_up (n := n) hn one_ne_zero true).2
    change 0 < (adj n true (adj n true 1)/orient true 1).im at he
    simpa [adj,orient] using he
  have h₃ : (1:ℂ) ≠ root n*root n := fun h => hpos.ne' (by rw [← h,one_im])
  have h₄ : (1:ℂ) ≠ -(root n*root n) := by
    intro h
    have he := congrArg im h
    rw [one_im,neg_im] at he
    linarith
  rw [tip_body (unitBody (by omega)) _ (dir_ne hn hr),
    show -dir n (root n) = dir n (-root n) by simp [dir],
    frame_bottom hn norm_one hu,frame_bottom hn norm_one ((norm_neg _).trans hu)]
  simp [bit_false h₁,bit_false h₂,bit_false h₃,bit_false h₄]

private theorem outer_one (hn : 5 ≤ n) :
    tip (frame n 1) (root n) (dir n (root n)) = -1 := by
  have hr := sec_root_ne n
  have hu : ‖root n‖ = 1 := cis_norm _
  have h₁ : root n ≠ -root n := fun h => hr (self_eq_neg.mp h)
  have h₂ : root n ≠ root n*root n := (adj_ne hn hr true).symm
  have h₃ : root n ≠ -(root n*root n) := by
    intro h
    rw [← mul_neg] at h
    have he : (1:ℂ) = -root n := mul_left_cancel₀ hr ((mul_one _).trans h)
    have ht := congrArg im he
    rw [one_im,neg_im] at ht
    linarith [root_up hn]
  rw [tip_body (unitBody (by omega)) _ (dir_ne hn hr),
    show -dir n (root n) = dir n (-root n) by simp [dir],
    frame_bottom hn norm_one hu,frame_bottom hn norm_one ((norm_neg _).trans hu)]
  simp [bit_false h₁,bit_false h₂,bit_false h₃,
    show root n ^ n = 1^n from root_mem (by omega)]

theorem outer_true (hn : 5 ≤ n) (x : ℝ) :
    tip (frame n 1) (line n 1 x) (adj n true (dir n 1)) = -bit (x = 1) := by
  rw [← out_true,adj_out,out_true,show adj n true 1 = root n by simp [adj]]
  by_cases h₁ : x = 1
  · rw [h₁,line_one,one_mul,outer_one hn,bit_true rfl]
  rw [bit_false h₁,neg_zero]
  by_cases h₀ : x = 0
  · rw [h₀,line_zero,outer_zero hn]
  by_contra hne
  have hd : ‖dir n (root n)‖ = ‖root n-1‖ := by simp [dir,root]
  have hz := (tip_incident hn norm_one (unitBody (by omega)) hd hne).1
  have hneq : line n 1 x ≠ 1 := fun he =>
    h₀ (line_injective hn one_ne_zero (he.trans (line_zero n 1).symm))
  have hneq' : line n 1 x ≠ 1*root n := fun he =>
    h₁ (line_injective hn one_ne_zero (he.trans (line_one n 1).symm))
  have hh := crown_high hn one_ne_zero (show (1:ℂ) ∈ crown n 1 from rfl) hz hneq hneq'
  exact hh.ne (height_line _ _ _).symm

def ends (b : Bool) (x : ℝ) : ℤ := if b then -bit (x = 1) else bit (x = 0)

theorem outer (hn : 5 ≤ n) (ha : a ∈ crown n 1) (b : Bool) (x : ℝ) :
    tip (frame n 1) (line n a x) (adj n b (dir n a)) = ends b x := by
  have hn' : 0 < n := by omega
  have hp := frame_symmetric hn'
  rw [line_mul n a,adj_mul n a,tip_rotate hn' hp ha]
  cases b
  · have he := mirror_profile hn' hp false x
    rw [flip_frame,Bool.not_false,outer_true hn,neg_neg] at he
    simpa [ends] using he
  exact outer_true hn x

def profile (n : ℕ) (w : ℝ) (P : Set ℂ) (s b : Bool) (x : ℝ) : ℤ :=
  tip (hand s P) (line n 1 (x/w)) (adj n b (dir n 1))

theorem profile_finite (hn : 5 ≤ n) (hw : 0 < w) (hp : Region P) (s b : Bool) :
    HasFiniteSupport (profile n w P s b) := by
  have hi : Injective (fun x : ℝ => line n 1 (x/w)) :=
    fun _ _ h => (div_left_inj₀ hw.ne').mp (line_injective hn one_ne_zero h)
  have hd := adj_ne_zero (by omega : 0 < n) (dir_ne hn one_ne_zero) b
  have he := HasFiniteSupport.comp_of_injective hi ((hand_region s hp).finite_tip hd)
  exact he

theorem profile_mirror (hn : 0 < n) (hw : 0 < w) (hp : Symmetric n 0 P) (s : Bool) (x : ℝ) :
    profile n w P s false x = -profile n w P (!s) true (w-x) := by
  have he : hand s P = Hepta.flip (hand (!s) P) := by
    cases s <;> simp [hand,Hepta.flip_flip]
  rw [profile,profile,he,mirror_profile hn (hand_symmetric _ hp),Bool.not_false,
    sub_div,div_self hw.ne']

end Poly.Rotation
