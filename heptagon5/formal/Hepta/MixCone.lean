module
public import Hepta.MixAngle

@[expose] public section
noncomputable section
namespace Hepta.Mix
open Complex
open scoped ComplexConjugate

open Real (pi)
open Q42 Gap

open Filter Topology Set
variable {p z : ℂ} (L : Layout 7)

theorem twist_path (hp : p^7=1) {e : ℂ} (he : e^7=1) :
    ∃ w : Germ L p, w.along (fun r => p*(1+r*(e-1))) := by
  apply Germ.path
  · have ht : Continuous (fun r : ℝ => p*(1+r*(e-1))) := by fun_prop
    simpa using (ht.continuousAt (x:=0)).tendsto.mono_left
      (nhdsWithin_le_nhds (s:=Ioi 0))
  have h₀ : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  filter_upwards [eventually_mem_nhdsWithin,h₀.eventually_lt_const (by norm_num : (0:ℝ)<1)]
    with r hr hr'
  apply (spin_frame hp).mpr
  rw [← Complex.real_smul]
  apply (convex_convexHull ℝ (crown 7 1)).add_smul_sub_mem
  · exact subset_convexHull ℝ _ (show (1:ℂ)^7=1^7 from rfl)
  · exact subset_convexHull ℝ _ (he.trans (one_pow _).symm)
  exact ⟨le_of_lt hr,hr'.le⟩

theorem twin_edge (hp : p^7=1) {e : ℂ} (he : e^7=1)
    (hs : ∀ w : Germ L p, ∀ᶠ x in (w.U : Filter ℂ), 1+z*(x/p-1) ∈ frame 7 1) :
    ∃ r : ℝ, 0<r ∧ 1+z*(r*(e-1))∈frame 7 1 := by
  obtain ⟨w,hw⟩ := twist_path L hp he
  have hc : IsClosed (frame 7 1) := by
    rw [← L.cover]
    exact isClosed_iUnion_of_finite fun i => (L.region i).closed
  have hf : Continuous (fun x => 1+z*(x/p-1)) := by fun_prop
  obtain ⟨r,hr,hy⟩ := hw _ (hc.preimage hf) (hs w)
  have hn : p≠0 := fun he => by simp [he] at hp
  refine ⟨r,hr,?_⟩
  change 1+z*(p*(1+r*(e-1))/p-1) ∈ frame 7 1 at hy
  rwa [mul_div_cancel_left₀ _ hn,add_sub_cancel_left] at hy

theorem same_cone (hp : p^7=1) (hz : ‖z‖=1)
    (hs : ∀ w : Germ L p, ∀ᶠ x in (w.U : Filter ℂ), 1+z*(x/p-1) ∈ frame 7 1) : z=1 := by
  obtain ⟨r,hr,hy⟩ := twin_edge L hp h.seventh.pow_eq_one hs
  obtain ⟨s,ht,hv⟩ := twin_edge L hp
    (show (conj (ρ^6))^7=1 by rw [← map_pow,h.seventh.pow_eq_one,map_one]) hs
  have hc : conj (1+z*(s*(conj (ρ^6)-1)))∈flip (frame 7 1) := ⟨_,hv,rfl⟩
  rw [flip_frame,map_add,map_one,map_mul,map_mul,conj_ofReal,map_sub,conj_conj,map_one] at hc
  have ha := h.edge_test hr hy
  have hb := h.edge_test ht hc
  rw [conj_im,mul_neg] at hb
  have hi : z.im=0 :=
    (mul_eq_zero.mp (le_antisymm (neg_nonneg.mp hb) ha)).resolve_left (abs_pos.mp h.sine)
  have hr' := sq_norm_sub_sq_re z
  rw [hz,hi] at hr'
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (show z.re^2=(1:ℝ)^2 by linarith) with h₁|h₁
  · exact Complex.ext h₁ hi
  have he : z= -1 := Complex.ext h₁ (by simp [hi])
  have hp' := (re_le_norm _).trans (frame_disk hy)
  rw [he,neg_one_mul,add_re,one_re,neg_re,mul_re,ofReal_re,ofReal_im,zero_mul,
      sub_zero,sub_re,one_re] at hp'
  have hn : (ρ^6).re<1 := by
    have hv := near_one (t:=0) (by norm_num) (by norm_num)
    rwa [tick_zero,Circle.coe_one,one_re] at hv
  linarith only [hp',mul_pos hr (sub_pos.mpr hn)]

end Hepta.Mix

