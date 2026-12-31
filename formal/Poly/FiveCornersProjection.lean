module

public import Poly.FiveCornersLocal

@[expose] public section

/-! A reflection in a line whose direction lies less than half a vertex
spacing from v preserves projection onto that direction. The supporting
cone estimate makes v the unique maximizer of that projection. -/

noncomputable section
namespace Poly.FiveCorners
open Set Hepta Complex Filter TwoCenters.Gap
open scoped ComplexConjugate Topology Real
variable {n : ℕ} {k p x d : ℤ} {t : ℝ} {v : ℂ}

private theorem normal_close (hn : 3 ≤ n) (hx : closeEnd x (k*n)) (p : ℤ) :
    dist (node n p x) (coeff k * conj (node n p x)) < 2*beta n := by
  let e := (x:ℝ)*alpha n - k*π/6
  have hα := alpha_pos hn
  have he : |e| < alpha n := by
    have h₁ : -6 < 6*(x:ℝ) - k*n := by exact_mod_cast hx.1
    have h₂ : 6*(x:ℝ) - k*n < 6 := by exact_mod_cast hx.2
    have h₃ : (k:ℝ)*n*alpha n = k*π := by rw [mul_assoc,alpha_mul hn]
    unfold e
    rw [abs_lt]
    constructor
    · linarith [mul_lt_mul_of_pos_right h₁ hα]
    · linarith [mul_lt_mul_of_pos_right h₂ hα]
  have hl : alpha n ≤ π/2 := by unfold alpha; linarith [(angle hn).2,Real.pi_pos]
  have hsin : |Real.sin e| < Real.sin (alpha n) := by
    have h₁ : -alpha n < e ∧ e < alpha n := abs_lt.mp he
    rw [abs_lt]
    constructor
    · rw [neg_lt, ← Real.sin_neg]
      exact Real.strictMonoOn_sin (show -e ∈ Icc (-(π/2)) (π/2) by constructor <;> linarith)
        (show alpha n ∈ Icc (-(π/2)) (π/2) by constructor <;> linarith) (by linarith)
    · exact Real.strictMonoOn_sin (show e ∈ Icc (-(π/2)) (π/2) by constructor <;> linarith)
        (show alpha n ∈ Icc (-(π/2)) (π/2) by constructor <;> linarith) h₁.2
  rw [node, rot, coeff, map_mul,conj_ofReal,← cis_neg',mul_left_comm,
    ← cis_add, dist_eq_norm, ← mul_sub, norm_mul,sigma_norm,one_mul,← dist_eq_norm,
    cis_distance, show (x*alpha n - (k*π/3 + -(x*alpha n)))/2 = e by unfold e; ring]
  exact mul_lt_mul_of_pos_left hsin zero_lt_two

private theorem projection_fixed (hn : 3 ≤ n) (ho : Odd n) (hv : v ∈ crown n 1)
    (hm : reflect t k v ∈ frame n 1) (hc : dist v (coeff k * conj v) < 2*beta n) :
    reflect t k v = v := by
  let u := coeff k
  let z := reflect t k v - v
  have hu : u * conj u = 1 := by rw [mul_conj,← Complex.sq_norm,coeff_norm]; simp
  have hflip : u * conj z = -z := by
    unfold z reflect spin
    simp only [map_sub,map_add,map_mul,conj_ofReal,conj_conj]
    change u * (t + conj u * (v - t) - conj v) = -(t + u*(conj v - t) - v)
    linear_combination (v-t) * hu
  have he : (z * conj (u * conj v)).re = -(z * conj v).re := by
    have h : u * conj z * conj (u * conj v) = conj (z * conj v) := by
      rw [map_mul,map_mul,conj_conj]
      linear_combination (conj z * v) * hu
    rw [hflip, neg_mul] at h
    rw [← neg_inj,← neg_re,h,conj_re,neg_neg]
  have hp : beta n*‖z‖ ≤ -(z*conj v).re := by
    have h := cone hn ho hv hm
    unfold z
    rw [sub_mul,sub_re,mul_conj,ofReal_re,← Complex.sq_norm,crown_unit ho.pos norm_one hv]
    rw [dist_eq_norm] at h
    linarith
  have hb := re_le_norm (z * conj (u*conj v-v))
  rw [norm_mul,norm_conj,← dist_eq_norm (u*conj v) v, dist_comm, map_sub,mul_sub,sub_re,he] at hb
  by_contra h
  have h₀ : 0 < ‖z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h)
  change dist v (u*conj v) < 2*beta n at hc
  linarith [mul_lt_mul_of_pos_left hc h₀]

/-- The local projection obstruction for a noncentral reflection. -/
theorem projection (hn : 3 ≤ n) (ho : Odd n) (ht : t ≠ 0)
    (hk : coeff k ≠ 1) (hp : x%2 = p) (hx : closeEnd x (k*n)) :
    ¬ ∀ᶠ z in 𝓝 (node n p x), z ∈ frame n 1 → z ∈ fit n t (-k) := by
  intro h
  have hl : ∀ᶠ z in 𝓝 (node n p x), z ∈ frame n 1 → reflect t k z ∈ frame n 1 := by
    filter_upwards [h] with z hz
    intro hz'
    have hh : conj (spin t (-k) z) ∈ frame n 1 := frame_conj (hz hz')
    rwa [spin_conj, neg_neg] at hh
  have hv := node_vertex hn ho hp
  have hm := hl.self_of_nhds (subset_convexHull ℝ _ hv)
  have he := projection_fixed hn ho hv hm (normal_close hn hx p)
  have h₀ := local_origin hn ho hv he hl
  have hne := mul_ne_zero (ofReal_ne_zero.mpr ht) (sub_ne_zero.mpr hk)
  apply hne
  simp only [reflect,spin,map_zero] at h₀
  linear_combination -h₀

theorem no_core_end (hn : 3 ≤ n) (ho : Odd n) (ht : t ≠ 0)
    (hd : d = 1 ∨ d = 2) (hp : x%2 = p)
    (hx : closeEnd x (d*n) ∨ closeEnd x (-(d*n))) :
    ¬ ∀ᶠ z in 𝓝 (node n p x), z ∈ frame n 1 → z ∈ core n t d := by
  have hk := coeff_ne (k := d) (by omega) (by omega)
  intro h
  rcases hx with hx|hx
  · exact projection hn ho ht hk hp hx (h.mono fun _ hz hz' => (hz hz').2)
  · have hk' : coeff (-d) ≠ 1 := by
      intro he
      rw [coeff_neg] at he
      exact hk (by rw [← conj_conj (coeff d), he, map_one])
    rw [← neg_mul] at hx
    exact projection hn ho ht hk' hp hx (by
      rw [neg_neg]
      exact h.mono fun _ hz hz' => (hz hz').1)

theorem no_central_end (hn : 7 ≤ n) (ho : Odd n) (ht : 0 < t*sigma p)
    (hp : x%2 = p) (hx₀ : 0 ≤ x) (hx₁ : x ≤ n) (hx : closeEnd x (4*n)) :
    ¬ ∀ᶠ z in 𝓝 (node n p x), z ∈ frame n 1 → z ∈ central n t 1 := by
  have hn' : 3 ≤ n := by omega
  have hm : node n p x ∉ fit n t (-1) := by
    intro h
    have := (back_interval hn' ht (k := 1) (by omega) (by omega) (by omega) hx₁ h).2
    unfold closeEnd at hx
    omega
  intro h
  apply projection hn' ho (left_ne_zero_of_mul (ne_of_gt ht))
    (coeff_ne (k := 4) (by omega) (by omega)) hp hx
  filter_upwards [h,(fit_closed ho.pos t (-1)).isOpen_compl.eventually_mem hm] with z hz hz'
  intro hP
  rcases hz hP with (hf|hf)|hf
  · exact (hz' hf.2).elim
  · exact (hz' hf.1).elim
  · change spin t (-4) z ∈ frame n 1
    rw [spin_two]
    exact hf.2

end Poly.FiveCorners
