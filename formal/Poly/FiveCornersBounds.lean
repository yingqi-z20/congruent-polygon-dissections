module

public import Poly.FiveCorners

@[expose] public section

/-! Parameter bounds for the two remaining configurations of
decidability/五等分的六点检验.md, section 1. The sign of the centre
and the reflection flag are both arbitrary. -/

noncomputable section
namespace Poly.FiveCorners
open Set Hepta Complex
open scoped ComplexConjugate Real
variable {n h : ℕ} {p x : ℤ} {t : ℝ} {u z : ℂ} {Q : Set ℂ} {e : Bool}

/-- The five placements in equation (1) of the six-point test. -/
def remaining (t : ℝ) (e : Bool) (u : ℂ) (Q : Set ℂ) : Set ℂ :=
  let A := (u * ·) '' Q
  let B := spin t 1 '' Q
  Q ∪ A ∪ Hepta.flip A ∪ spin t 2 '' Q ∪ (if e then Hepta.flip B else B)

theorem first_two (hcv : remaining t e u Q = frame n 1) (hz : z ∈ Q) :
    z ∈ frame n 1 ∧ z ∈ arm n t 1 := by
  refine ⟨hcv.subset (.inl (.inl (.inl (.inl hz)))),?_,
    hcv.subset (.inl (.inr (mem_image_of_mem _ hz)))⟩
  have h : spin t 1 z ∈ spin t 1 '' Q := mem_image_of_mem _ hz
  cases e
  · exact hcv.subset (.inr h)
  · have hc : conj (spin t 1 z) ∈ frame n 1 := hcv.subset (.inr (mem_image_of_mem _ h))
    change spin t 1 z ∈ frame n 1
    simpa only [conj_conj] using frame_conj hc

theorem coeff_two : ‖1-coeff 2‖^2 = 3 := by
  rw [Complex.sq_norm,normSq_sub,← Complex.sq_norm (coeff 2),coeff_norm,
    normSq_one,one_mul,conj_re,coeff,cis,exp_ofReal_mul_I_re]
  rw [show (2:ℤ)*π/3 = 2*(π/3) by push_cast; ring,Real.cos_two_mul,Real.cos_pi_div_three]
  norm_num

theorem abs_bound (hn : 0 < n) (hcv : remaining t e u Q = frame n 1) :
    3*t^2 ≤ 4 ∧ |t| ≤ 6/5 := by
  have hQ : Q.Nonempty := by
    by_contra he
    have h1 := hcv.symm.subset (subset_convexHull ℝ _ (show (1:ℂ) ∈ crown n 1 from rfl))
    rw [not_nonempty_iff_eq_empty.mp he] at h1
    cases e <;> simp [remaining,Hepta.flip] at h1
  obtain ⟨z,hz⟩ := hQ
  obtain ⟨hz',_,hf⟩ := first_two hcv hz
  have hs : ‖(1-coeff 2)*(t:ℂ)‖ ≤ 2 := by
    rw [show (1-coeff 2)*(t:ℂ) = spin t 2 z - coeff 2*z by unfold spin; ring]
    refine (norm_sub_le ..).trans ?_
    rw [norm_mul,coeff_norm,one_mul]
    exact (add_le_add (frame_norm_le hn hf) (frame_norm_le hn hz')).trans (by norm_num)
  have h := pow_le_pow_left₀ (norm_nonneg _) hs 2
  rw [norm_mul,mul_pow,coeff_two,norm_real,Real.norm_eq_abs,sq_abs] at h
  exact ⟨by linarith, by nlinarith [sq_abs t]⟩

private theorem remaining_options (hu : ‖u‖ = 1) (hcv : remaining t e u Q = frame n 1)
    (hz : z ∈ frame n 1) :
    z ∈ central n t 1 ∨ conj u*z ∈ Q ∨ conj u*conj z ∈ Q := by
  have hp {y : ℂ} (hy : y ∈ Q) : spin t 1 y ∈ core n t 1 := by
    change spin t 1 (spin t 1 y) ∈ frame n 1 ∧ spin t (-1) (spin t 1 y) ∈ frame n 1
    rw [spin_add,spin_add,neg_add_cancel,spin_zero]
    exact ⟨(first_two hcv hy).2.2,(first_two hcv hy).1⟩
  have hi {y : ℂ} (hy : y ∈ Q) : conj u*(u*y) ∈ Q := by
    rwa [← mul_assoc,mul_comm (conj u),unit_prod hu,one_mul]
  rw [← hcv] at hz
  rcases hz with (((hz|⟨y,hy,rfl⟩)|⟨_,⟨y,hy,rfl⟩,rfl⟩)|⟨y,hy,rfl⟩)|hz
  · exact .inl (.inr (first_two hcv hz).2)
  · exact .inr (.inl (hi hy))
  · right; right; rw [conj_conj]; exact hi hy
  · left
    left
    right
    change spin t (-1) (spin t 2 y) ∈ frame n 1 ∧ spin t (2 * -1) (spin t 2 y) ∈ frame n 1
    rw [spin_add,spin_add,show 2 * (-1:ℤ) + 2 = 0 by decide,spin_zero]
    exact ⟨(first_two hcv hy).2.1,(first_two hcv hy).1⟩
  · left
    left
    left
    cases e
    · obtain ⟨y,hy,rfl⟩ := hz
      exact hp hy
    · obtain ⟨_,⟨y,hy,rfl⟩,rfl⟩ := hz
      exact core_conj (hp hy)

private theorem far_index (hn : 7 ≤ n) (ho : Odd n) (ht : t ≠ 0) (hh : 0 < h) (hh' : h < n)
    (hcv : remaining t e (rot n (2*h)) Q = frame n 1) :
    (n:ℤ)-3 < 6*h ∧ 12*(h:ℤ) < 7*n+6 := by
  have hn' : 3 ≤ n := by omega
  obtain ⟨p,x,hx₀,hx₁,hp,ht'⟩ : ∃ p x : ℤ, (n:ℤ)-1 ≤ x ∧ x ≤ n ∧ x%2=p ∧ 0 < t*sigma p := by
    obtain ⟨k,hk⟩ := ho
    rcases lt_or_gt_of_ne ht with h|h
    · exact ⟨1,n,by omega,by omega,by omega,by simpa [sigma]⟩
    · exact ⟨0,n-1,by omega,by omega,by omega,by simpa [sigma]⟩
  have hc {a : ℤ} (ha : -(n:ℤ) ≤ a) (ha' : a ≤ n) (hz : node n p a ∈ Q) :
      -(n:ℤ) < 6*a ∧ 6*a < 4*n := by
    obtain ⟨_,h₁,h₂⟩ := first_two hcv hz
    have hl := (turn_interval hn' ht' (k:=1) (by decide) (by decide) ha ha' h₁).1
    have hu := (turn_interval hn' ht' (k:=2) (by decide) (by decide) ha ha' h₂).2
    omega
  have hu : ‖rot n (2*h)‖ = 1 := cis_norm _
  have hv := subset_convexHull ℝ _ (node_vertex hn' ho hp)
  rcases remaining_options hu hcv hv with h|h|hw
  · have := central_interval hn' ht' (.inl rfl) (by omega) hx₁ h
    omega
  · rw [← node_sub] at h
    have := hc (by omega) (by omega) h
    omega
  · rw [← node_neg,← node_sub,show -x-2*(h:ℤ) = (2*(n:ℤ)-x-2*h)-2*n by ring,node_cycle hn'] at hw
    have := hc (by omega) (by omega) hw
    omega

/-- In degrees the two bounds say 60 − 180/n < φ < 210 + 180/n
and 40 ≤ φ ≤ 230, where φ = 360h/n. -/
theorem angle_bound (hn : 7 ≤ n) (hcop : Nat.Coprime n 6) (ht : t ≠ 0)
    (hh : 0 < h) (hh' : h < n) (hcv : remaining t e (root n ^ h) Q = frame n 1) :
    ((n:ℤ)-3 < 6*h ∧ 12*(h:ℤ) < 7*n+6) ∧ n ≤ 9*h ∧ 36*h ≤ 23*n := by
  have ho := Nat.coprime_two_right.mp (hcop.coprime_dvd_right (by decide : 2 ∣ 6))
  have hr : root n ^ h = rot n (2*h) := by
    rw [root_pow,rot]
    congr 1
    unfold step alpha TwoCenters.Gap.theta
    push_cast
    ring
  rw [hr] at hcv
  have ha := far_index hn ho ht hh hh' hcv
  refine ⟨ha,?_⟩
  omega

end Poly.FiveCorners
