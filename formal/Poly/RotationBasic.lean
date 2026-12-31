module

public import Poly.OrbitGroupsCorner

@[expose] public section

/-! The order of a rotation symmetry is at most the number of sides.
We compare support functionals at one occupied corner. No convexity,
connectedness or boundary regularity is needed for this bound. -/

noncomputable section
namespace Poly.Rotation
open Set Hepta Complex OrbitGroups
open scoped ComplexConjugate

variable {n m k : ℕ} {P : Set ℂ} {c : ℂ}

/-- Invariance under the rotations of an m-gon about c. -/
def Symmetric (m : ℕ) (c : ℂ) (P : Set ℂ) : Prop :=
  ∀ u ∈ crown m 1, ∀ z ∈ P, c + u * (z-c) ∈ P

theorem root_mem (hm : 0 < m) : root m ∈ crown m 1 :=
  (root_primitive hm).pow_eq_one.trans (one_pow _).symm

theorem conj_mem {u : ℂ} (hu : u ∈ crown m 1) : conj u ∈ crown m 1 := by
  change u^m = 1^m at hu
  change (conj u)^m = 1^m
  rw [← map_pow, hu, map_pow, map_one]

/-- The single generator suffices, even if only inclusion is assumed. -/
theorem symmetric_iff (hm : 0 < m) : Symmetric m c P ↔
    ∀ z ∈ P, c + root m * (z-c) ∈ P := by
  refine ⟨fun h => h _ (root_mem hm), ?_⟩
  intro h u hu z hz
  let _ : NeZero m := ⟨hm.ne'⟩
  obtain ⟨i,hi,rfl⟩ := (root_primitive hm).eq_pow_of_pow_eq_one
    (show u^m = 1 from Eq.trans hu (one_pow _))
  clear hi hu
  induction i with
  | zero => simpa using hz
  | succ i ih =>
    rw [pow_succ',mul_assoc]
    simpa only [add_sub_cancel_left] using h _ ih

theorem Symmetric.image (h : Symmetric m c P) (g : Iso) :
    Symmetric m (g c) (g '' P) := by
  obtain ⟨u,b,hg⟩ := iso_form g
  rintro q hq _ ⟨z,hz,rfl⟩
  cases b
  · refine ⟨_,h q hq z hz,?_⟩
    rw [hg,hg c,hg z]
    simp only [Bool.false_eq_true, ↓reduceIte]
    ring
  · refine ⟨_,h _ (conj_mem hq) z hz,?_⟩
    rw [hg,hg c,hg z]
    simp only [↓reduceIte, map_add, map_mul, map_sub, conj_conj]
    ring

theorem Symmetric.part {D : Dissection n k} (h : Symmetric m c D.P) (i : Fin k) :
    Symmetric m (D.f i c) (D.part i) := h.image _

/-- If the centre were at or beyond the support line, every point of
the orbit would be forced to coincide with the centre. -/
theorem Symmetric.center_lt_one (h : Symmetric m c P) (hm : 3 ≤ m)
    (hn : 0 < n) (ht : (interior P).Nonempty) (hs : P ⊆ frame n 1) : c.re < 1 := by
  by_contra! hc
  have hsub : P ⊆ {c} := by
    intro z hz
    have he (q) (hq : q ∈ crown m 1) : ((z-c)/q).re ≤ 0 := by
      have ha := h _ (crown_div one_ne_zero (show (1:ℂ) ∈ crown m 1 from rfl) hq) z hz
      have hb := (re_le_norm _).trans (frame_norm_le hn (hs ha))
      rw [one_div, inv_mul_eq_div, add_re] at hb
      linarith
    have hw := (support_polygon hm (z-c) 0 (fun q hq => by
      rw [secScore_apply,zero_mul]
      exact add_nonpos (he _ hq) (he _ (next_mem hq (by omega))))).1
    exact sub_eq_zero.mp (norm_le_zero_iff.mp hw)
  have hh := ht.mono (interior_mono hsub)
  rw [interior_singleton] at hh
  exact not_nonempty_empty hh

private theorem im_sq (n : ℕ) : (root n).im ^ 2 = 1 - (root n).re ^ 2 := by
  have h : ‖root n‖ ^ 2 = (1:ℝ) ^ 2 := congrArg (· ^ 2) (cis_norm _)
  rw [Complex.sq_norm,normSq_apply] at h
  linarith

private theorem re_lt (hn : 3 ≤ n) (h : n < m) : (root n).re < (root m).re := by
  obtain ⟨hn₀,hn₁⟩ := sec_step_bounds hn
  obtain ⟨hm₀,hm₁⟩ := sec_step_bounds (show 3 ≤ m by omega)
  rw [root,root,cis,cis,exp_ofReal_mul_I_re,exp_ofReal_mul_I_re]
  refine Real.strictAntiOn_cos ⟨hm₀.le,hm₁.le⟩ ⟨hn₀.le,hn₁.le⟩ ?_
  exact div_lt_div_of_pos_left (mul_pos zero_lt_two Real.pi_pos)
    (by exact_mod_cast (show 0 < n by omega)) (by exact_mod_cast h)

private theorem turn_gt (hn : 3 ≤ n) (h : n < m) :
    (1+(root n).re) * (1-(root m).re) < (root n).im * (root m).im := by
  have hm : 3 ≤ m := by omega
  have h₁ : 0 < 1+(root n).re := by linarith [(sec_root_re_bounds hn).1]
  have h₂ := sub_pos.mpr (sec_root_re_bounds hm).2
  have h₃ := sub_pos.mpr (re_lt hn h)
  by_contra! he
  have hb := pow_le_pow_left₀ (mul_pos (sec_root_im_pos hn) (sec_root_im_pos hm)).le he 2
  rw [mul_pow,im_sq,im_sq] at hb
  have hc := mul_pos (mul_pos h₁ h₂) h₃
  linarith

theorem score_one (n : ℕ) (z : ℂ) :
    secScore n 1 z = (1+(root n).re)*z.re + (root n).im*z.im := by
  rw [secScore_apply,div_one,one_mul,div_eq_mul_inv,inv_eq_conj (show ‖root n‖ = 1 from cis_norm _),
    mul_re,conj_re,conj_im]
  ring

theorem score_prev (n : ℕ) (z : ℂ) :
    secScore n (1/root n) z = (1+(root n).re)*z.re - (root n).im*z.im := by
  rw [secScore_apply,div_mul_cancel₀ _ (sec_root_ne n),div_one,one_div,div_inv_eq_mul,mul_re]
  ring

theorem Symmetric.corner_order_le (h : Symmetric m c P) (hn : 3 ≤ n)
    (ht : (interior P).Nonempty) (hs : P ⊆ frame n 1) (hv : (1:ℂ) ∈ P) : m ≤ n := by
  by_contra! he
  have hm : 0 < m := by omega
  have hp := sub_pos.mpr (h.center_lt_one (by omega) (by omega) ht hs)
  have h1 : (1:ℂ) ∈ crown n 1 := rfl
  have h₂ := crown_div one_ne_zero h1 (root_mem (by omega : 0 < n))
  have ha := secScore_bound hn h1 (hs (h _ (root_mem hm) _ hv))
  have hb := secScore_bound hn h₂ (hs (h _ (conj_mem (root_mem hm)) _ hv))
  rw [score_one] at ha
  rw [score_prev] at hb
  simp only [add_re,add_im,mul_re,mul_im,sub_re,sub_im,one_re,one_im,conj_re,conj_im] at ha hb
  linarith only [ha,hb,mul_pos hp (sub_pos.mpr (turn_gt hn he))]

/-- The rotation bound, also valid for a triangle or square. -/
theorem order_le (D : Dissection n k) (hn : 3 ≤ n) (h : Symmetric m c D.P) : m ≤ n := by
  obtain ⟨i,hi⟩ := D.covered (subset_convexHull ℝ _ (show (1:ℂ) ∈ crown n 1 from rfl))
  exact (h.part (D := D) i).corner_order_le hn (D.part_thick _) (D.sub _) hi

end Poly.Rotation
