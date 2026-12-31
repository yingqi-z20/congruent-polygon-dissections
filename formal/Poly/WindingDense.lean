module

public import Poly.WindingConvex

@[expose] public section

/-! The six exceptional lines may be removed simultaneously. -/

noncomputable section
namespace Poly.Winding
open Set Complex
open scoped Topology

variable {a b c : ℂ}

private theorem dense_ne (f : ℂ → ℝ) (r : ℝ) (v : ℂ) {s : ℝ} (hs : s ≠ 0)
    (hf : ∀ z : ℂ, ∀ t : ℝ, f (z + t • v) = f z + t*s) :
    Dense {z | f z ≠ r} := by
  intro z
  by_cases hz : f z = r
  · have ht : Filter.Tendsto (fun t : ℝ => z + t • v) (𝓝[≠] (0:ℝ)) (𝓝 z) := by
      have hc : Continuous (fun t : ℝ => z + t • v) := by fun_prop
      simpa using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := {(0:ℝ)}ᶜ))
    apply mem_closure_of_tendsto ht
    filter_upwards [self_mem_nhdsWithin] with t h
    change t ≠ 0 at h
    rw [hf,hz]
    exact ne_of_eq_of_ne (add_comm _ _) (by simpa using mul_ne_zero h hs)
  · exact subset_closure hz

private theorem dense_re (a : ℂ) : Dense {z : ℂ | z.re ≠ a.re} :=
  dense_ne re a.re 1 (s := 1) one_ne_zero (by simp)

private theorem dense_edge (hp : 0 < det (b-a) (c-a)) :
    Dense {z : ℂ | det (b-a) (z-a) ≠ 0} := by
  apply dense_ne _ _ (c-a) hp.ne'
  intro z t
  simp only [det,add_re,add_im,sub_re,sub_im,smul_re,smul_im,smul_eq_mul]
  ring

private theorem good_set (a b c : ℂ) :
    {z | Good z a b c} = {z : ℂ | z.re ≠ a.re} ∩
      ({z : ℂ | z.re ≠ b.re} ∩
      ({z : ℂ | z.re ≠ c.re} ∩
      ({z : ℂ | det (b-a) (z-a) ≠ 0} ∩
      ({z : ℂ | det (c-b) (z-b) ≠ 0} ∩
       {z : ℂ | det (a-c) (z-c) ≠ 0})))) := rfl

theorem isOpen_good (a b c : ℂ) : IsOpen {z | Good z a b c} := by
  rw [good_set]
  repeat' apply IsOpen.inter
  all_goals
    first
    | exact isOpen_ne_fun continuous_re continuous_const
    | exact isOpen_ne_fun (continuous_det _ _) continuous_const

theorem dense_good (hp : 0 < det (b-a) (c-a)) : Dense {z | Good z a b c} := by
  have hp' : 0 < det (c-b) (a-b) := by rw [det_rotate]; exact hp
  have hp'' : 0 < det (a-c) (b-c) := by rw [det_rotate]; exact hp'
  rw [good_set]
  refine (dense_re a).inter_of_isOpen_left
    ((dense_re b).inter_of_isOpen_left
    ((dense_re c).inter_of_isOpen_left
    ((dense_edge hp).inter_of_isOpen_left
    ((dense_edge hp').inter_of_isOpen_left (dense_edge hp'') ?_) ?_) ?_) ?_) ?_
  all_goals
    first
    | exact isOpen_ne_fun continuous_re continuous_const
    | exact isOpen_ne_fun (continuous_det _ _) continuous_const

end Poly.Winding
