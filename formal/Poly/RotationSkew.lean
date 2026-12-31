module

public import Poly.RotationTerminal

@[expose] public section

/-! The difference of endpoint jumps in a pair of complementary
directions. An aligned copy has the same total for either hand. -/

noncomputable section
namespace Poly.Rotation
open Set Hepta Complex Function
open scoped Real ComplexConjugate

variable {n k : ℕ} {D : Dissection n k} {P : Set ℂ} {c a z : ℂ} {w t : ℝ} {i : Fin k}

def skew (P : Set ℂ) (z d : ℂ) (t : ℝ) :=
  tip P z (cis (π-t)*d) - tip P z (cis t*d)

theorem skew_turn (hn : 0 < n) (h : Symmetric n 0 P) (ha : a ∈ crown n 1)
    (z d : ℂ) (t : ℝ) : skew P (a*z) (a*d) t = skew P z d t := by
  rw [skew,skew,mul_left_comm _ a,mul_left_comm (cis t) a,tip_rotate hn h ha,tip_rotate hn h ha]

theorem skew_flip (hn : 5 ≤ n) (h : Symmetric n 0 P) (x t : ℝ) :
    skew (Hepta.flip P) (line n 1 x) (base n) t = skew P (line n 1 (1-x)) (base n) t := by
  have hn' : 0 < n := by omega
  have he (y : ℝ) : root n * conj (ray n y) = ray n (π-y) := by
    rw [conj_ray,ray,ray,← mul_assoc,root,← cis_add]
    congr 2
    unfold beta
    ring
  have hh (y : ℝ) : tip (Hepta.flip P) (line n 1 x) (ray n y) =
      -tip P (line n 1 (1-x)) (ray n (π-y)) := by
    rw [tip_flip,← tip_rotate hn' h (root_mem hn') (conj _),line_mirror,he]
  rw [skew,skew,← ray,← ray,hh,hh,sub_sub_cancel]
  abel

theorem skew_rays (ht : t ∈ Ioo (0:ℝ) π) (P : Set ℂ) (z d : ℂ) :
    skew P z d t = rays P z d (π-t) - rays P z d t := by
  have hh : π-t ∈ Ioo (0:ℝ) π := ⟨by linarith [ht.2],by linarith [ht.1]⟩
  rw [skew,rays,rays,ite_eq_left ht,ite_eq_left hh]

theorem skew_finite (hp : Region P) (hd : a ≠ 0) {f : ℝ → ℂ} (hf : Injective f) (t : ℝ) :
    HasFiniteSupport (fun x => skew P (f x) a t) := by
  have h (s) := HasFiniteSupport.comp_of_injective hf
    (hp.finite_tip (mul_ne_zero (cis_ne s) hd))
  exact (h (π-t)).sub (h t)

theorem skew_outer (hn : 5 ≤ n) (ha : a ∈ crown n 1) (ht : t ∈ Ioc (0:ℝ) (step n)) (x : ℝ) :
    skew (frame n 1) (line n a x) (dir n a) t =
      (bit (x=0) + bit (x=1)) * bit (t=step n) := by
  have hh := beta_bounds hn
  have hπ := ht.2.trans_lt (hh.2.1.trans hh.2.2)
  have hn' : 0 < n := by omega
  rw [line_mul n a,dir_mul n a,skew_turn hn' (frame_symmetric hn') ha,
    skew_rays ⟨ht.1,hπ⟩,← base,rays_frame hn,rays_frame hn,
    bit_false (ht.2.trans_lt hh.2.1).ne,
    bit_false (show π-t ≠ step n by unfold beta at hh; linarith [ht.2,hh.2.1])]
  have he : π-t = beta n ↔ t=step n := sub_right_inj
  rw [he]
  ring

theorem skew_outer_total (hn : 5 ≤ n) (ha : a ∈ crown n 1) (ht : t ∈ Ioc (0:ℝ) (step n)) :
    (∑ᶠ x : ℝ, skew (frame n 1) (line n a x) (dir n a) t) = 2*bit (t=step n) := by
  have hs : support (fun x : ℝ => skew (frame n 1) (line n a x) (dir n a) t) ⊆
      ↑({0,1} : Finset ℝ) := by
    intro x hx
    by_contra he
    simp only [Finset.mem_coe,Finset.mem_insert,Finset.mem_singleton,not_or] at he
    exact hx (by simp [skew_outer hn ha ht,he.1,he.2])
  rw [finsum_eq_sum_of_support_subset _ hs,Finset.sum_pair (zero_ne_one : (0:ℝ) ≠ 1),
    skew_outer hn ha ht,skew_outer hn ha ht]
  simp [two_mul]

def sample (n : ℕ) (P : Set ℂ) (θ t : ℝ) :=
  half P 1 (base n) (π-t-θ) - half P 1 (base n) (t-θ)

theorem sample_flip (hn : 5 ≤ n) (hp : Region P) (hs : P ⊆ frame n 1) (θ t : ℝ) :
    sample n (Hepta.flip P) θ t = sample n P (step n-θ) t := by
  rw [sample,sample,half_mirror hn hp hs,half_mirror hn hp hs,
    show beta n-(π-t-θ) = t-(step n-θ) by unfold beta; ring,
    show beta n-(t-θ) = π-t-(step n-θ) by unfold beta; ring]
  abel

namespace Views
variable (V : Views D c w)

def localSkew (D : Dissection n k) (c : ℂ) (w : ℝ) (a : ℂ) (t : ℝ) (i : Fin k) (x : ℝ) :=
  skew (block D c w i) ((line n a x-D.f i c)/(w:ℂ)) (dir n a) t

def load (D : Dissection n k) (c : ℂ) (w : ℝ) (a : ℂ) (t : ℝ) (i : Fin k) :=
  ∑ᶠ x, localSkew D c w a t i x

def unitLoad (t : ℝ) :=
  ∑ᶠ x : ℝ, skew V.tile (line n 1 (x/w)) (base n) t

include V in
theorem load_sum (hn : 5 ≤ n) (ha : a ∈ crown n 1) (ht : t ∈ Ioc (0:ℝ) (step n)) :
    (∑ i, load D c w a t i) = 2*bit (t=step n) := by
  have ha' := crown_ne ha (by omega) one_ne_zero
  have hd := dir_ne hn ha'
  have hw := ofReal_ne_zero.mpr V.pos.ne'
  have hf (i) : HasFiniteSupport (localSkew D c w a t i) := by
    have hi : Injective (fun x => (line n a x-D.f i c)/(w:ℂ)) := by
      intro x y he
      exact line_injective hn ha' (sub_left_inj.mp ((div_left_inj₀ hw).mp he))
    exact skew_finite (view_region V.pos (D.region i) _) hd hi t
  rw [← skew_outer_total hn ha ht]
  unfold load
  rw [sum_finsum_comm _ _ (fun i _ => hf i)]
  apply finsum_congr
  intro x
  unfold localSkew skew
  rw [Finset.sum_sub_distrib,sum_tips D V.sides V.pos c _ (mul_ne_zero (cis_ne _) hd),
    sum_tips D V.sides V.pos c _ (mul_ne_zero (cis_ne _) hd)]

theorem side_load (hn : 5 ≤ n) (ha : a ∈ crown n 1) (hi : V.OnSide a i) (t : ℝ) :
    load D c w a t i = V.unitLoad t := by
  unfold load localSkew
  have he (x) : (line n a x-D.f i c)/(w:ℂ) = line n a ((x-V.start a i)/w) := by
    have h := V.side_point hn ha hi ((x-V.start a i)/w)
    rw [mul_div_cancel₀ _ V.pos.ne',add_sub_cancel] at h
    rw [← h,add_sub_cancel_left,mul_div_cancel_left₀ _ (ofReal_ne_zero.mpr V.pos.ne')]
  have h (x) : skew (block D c w i) ((line n a x-D.f i c)/(w:ℂ)) (dir n a) t =
      skew (hand (V.rev i) V.tile) (line n 1 ((x-V.start a i)/w)) (base n) t := by
    rw [he,V.aligned hi.1,line_mul n a,dir_mul n a,
      skew_turn (by omega : 0 < n) (hand_symmetric _ V.tile_symmetric) ha]
    rfl
  simp_rw [h]
  unfold unitLoad
  cases V.rev i
  · exact finsum_comp_equiv (Equiv.subRight (V.start a i))
      (f := fun x => skew V.tile (line n 1 (x/w)) (base n) t)
  have hh (x) : skew (hand true V.tile) (line n 1 ((x-V.start a i)/w)) (base n) t =
      skew V.tile (line n 1 ((w+V.start a i-x)/w)) (base n) t := by
    refine (skew_flip hn V.tile_symmetric _ _).trans ?_
    rw [show 1-(x-V.start a i)/w = (w+V.start a i-x)/w by
      have hw := V.pos.ne'; field_simp; ring]
  simp_rw [hh]
  exact finsum_comp_equiv (Equiv.subLeft (w+V.start a i))
    (f := fun x => skew V.tile (line n 1 (x/w)) (base n) t)

theorem load_hit (hn : 5 ≤ n) (ha : a ∈ crown n 1) (hi : ¬V.OnSide a i)
    (hne : load D c w a t i ≠ 0) : i ∈ V.touches a := by
  rw [mem_touches]
  by_contra hno
  apply hne
  apply finsum_eq_zero_of_forall_eq_zero
  intro x
  let z := (line n a x-D.f i c)/(w:ℂ)
  have hp : Region (block D c w i) := view_region V.pos (D.region i) _
  have h0 (d) : tip (block D c w i) z d = 0 := by
    by_contra hne'
    have hm := V.block_sub i (tip_mem hp.closed hne')
    apply hno
    refine ⟨z,V.hit_of_mem hn ha hi hm ?_⟩
    rw [show D.f i c + (w:ℂ)*z = line n a x by
      unfold z; rw [mul_div_cancel₀ _ (ofReal_ne_zero.mpr V.pos.ne'),add_sub_cancel]]
    exact height_line ..
  exact sub_eq_zero.mpr ((h0 _).trans (h0 _).symm)


theorem hit_form (hn : 5 ≤ n) (ha : a ∈ crown n 1) (hi : i ∈ V.touches a) :
    ∃ θ ∈ Ioo (0:ℝ) (step n), V.Hit a i (a*cis θ) := by
  obtain ⟨z,hz⟩ := V.mem_touches.mp hi
  obtain ⟨θ,ht,rfl⟩ := hz.angle hn ha
  exact ⟨θ,ht,hz⟩

open scoped Classical in
def theta (a : ℂ) (i : Fin k) : ℝ :=
  if h : ∃ θ ∈ Ioo (0:ℝ) (step n), V.Hit a i (a*cis θ) then h.choose else 0

theorem theta_spec (hn : 5 ≤ n) (ha : a ∈ crown n 1) (hi : i ∈ V.touches a) :
    V.theta a i ∈ Ioo (0:ℝ) (step n) ∧ V.Hit a i (a*cis (V.theta a i)) := by
  have he := V.hit_form hn ha hi
  rw [theta,dite_eq_left he]
  exact he.choose_spec

def offset (s : Bool) (a : ℂ) (i : Fin k) :=
  if V.rev i = s then V.theta a i else step n - V.theta a i

theorem offset_range (hn : 5 ≤ n) (ha : a ∈ crown n 1) (hi : i ∈ V.touches a) (s : Bool) :
    V.offset s a i ∈ Ioo (0:ℝ) (step n) := by
  obtain ⟨⟨hx,hy⟩,_⟩ := V.theta_spec hn ha hi
  rw [offset]
  split <;> exact ⟨by linarith,by linarith⟩

theorem hit_load (hn : 5 ≤ n) (ha : a ∈ crown n 1) (ht : t ∈ Ioc (0:ℝ) (step n))
    (hi : i ∈ V.touches a) (s : Bool) :
    load D c w a t i = sample n (hand s V.tile) (V.offset s a i) t := by
  have ha' := crown_ne ha (by omega) one_ne_zero
  have hd := dir_ne hn ha'
  have hw := ofReal_ne_zero.mpr V.pos.ne'
  obtain ⟨hθ,h⟩ := V.theta_spec hn ha hi
  obtain ⟨x,hx⟩ := (height_eq hd).mp h.level
  change D.f i c + (w:ℂ)*(a*cis (V.theta a i)) = line n a x at hx
  have he : (line n a x-D.f i c)/(w:ℂ) = a*cis (V.theta a i) := by
    rw [← hx,add_sub_cancel_left,mul_div_cancel_left₀ _ hw]
  have hp : Region (block D c w i) := view_region V.pos (D.region i) _
  have hzero (y) (hy : y ≠ x) (d) :
      tip (block D c w i) ((line n a y-D.f i c)/(w:ℂ)) d = 0 := by
    by_contra hn'
    have hm := V.block_sub i (tip_mem hp.closed hn')
    have hb := h.unique hn ha (V.hit_of_mem hn ha h.off hm (by
      rw [mul_div_cancel₀ _ hw,add_sub_cancel]; exact height_line ..))
    rw [← he] at hb
    exact hy (line_injective hn ha' (sub_left_inj.mp ((div_left_inj₀ hw).mp hb)))
  have hπ := ht.2.trans_lt ((sec_step_bounds (by omega : 3 ≤ n)).2)
  rw [load,finsum_eq_single _ x (fun y hy => by rw [localSkew,skew,hzero y hy,hzero y hy,sub_self]),
    localSkew,he,skew_rays ⟨ht.1,hπ⟩,h.oblique hn ha hθ rfl,h.oblique hn ha hθ rfl,offset]
  split
  · next heq => rw [heq]; rfl
  next hne =>
    have heq : V.rev i = !s := (show ∀ x y : Bool, x ≠ y → x = !y by decide) _ _ hne
    rw [heq,hand_flip]
    exact sample_flip hn (hand_region _ V.tile_region) (V.hand_sub s) (V.theta a i) t

theorem disjoint_touches (a : ℂ) : Disjoint (V.along a) (V.touches a) := by
  rw [Finset.disjoint_left]
  intro i hi ht
  obtain ⟨_,hz⟩ := V.mem_touches.mp ht
  exact hz.off (V.mem_along.mp hi)

/-- The selected-direction statistic sums to 0 before the exterior angle
and to 2 at that angle. Every aligned piece contributes the same integer. -/
theorem balance (hn : 5 ≤ n) (ha : a ∈ crown n 1) (ht : t ∈ Ioc (0:ℝ) (step n)) (s : Bool) :
    ((V.along a).card:ℤ) * V.unitLoad t +
      (∑ i ∈ V.touches a, sample n (hand s V.tile) (V.offset s a i) t) = 2*bit (t=step n) := by
  have he := V.load_sum hn ha ht
  rw [← Finset.sum_subset (Finset.subset_univ (V.along a ∪ V.touches a)) ?_,
    Finset.sum_union (V.disjoint_touches a),Finset.sum_congr rfl (fun i hi =>
      V.side_load hn ha (V.mem_along.mp hi) t),Finset.sum_congr (s₁ := V.touches a)
      rfl (fun i hi => V.hit_load hn ha ht hi s),Finset.sum_const,nsmul_eq_mul] at he
  · exact he
  intro i _ hi
  rw [Finset.mem_union,not_or] at hi
  exact by_contra fun h => hi.2 (V.load_hit hn ha (fun hh => hi.1 (V.mem_along.mpr hh)) h)

end Views
end Poly.Rotation
