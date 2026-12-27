module
public import Hepta.TwoMoments

@[expose] public section
noncomputable section
namespace Hepta.Gr
open Function Finset Rot

variable {g : Fin 5 → Placement} {τ : Weight} {L : Layout 7} {d : Rate}

def trivialSeven (τ : Weight) := ∀ y : Circle, y ^ 7 = 1 → τ y = 1

theorem seven_trivial (τ : Weight) : trivialSeven (τ^7) := by
  intro y hy
  rw [MonoidHom.pow_apply,← map_pow,hy,map_one]

theorem T_chi (h : trivialSeven τ) : T τ chi = 7 := by
  have he (y : Circle) : τ y * scalar (chi y) = scalar (chi y) := by
    by_cases hy : y ^ 7 = 1
    · rw [h y hy,one_mul]
    · simp [chi_ite,hy]
  simp_rw [T,he]
  rw [← map_finsum _ chi_count.1,chi_count.2,map_ofNat]

theorem T_rhs (h : trivialSeven τ) (z s : ℂ) (hs : τ (-1) = scalar s) (he : s*s = 1) :
    T τ (fun y => z * (chi y + s * chi (-y))) = scalar (z*14) := by
  have hg := T_shift τ (-1) chi
  simp only [mul_neg_one,inv_neg,inv_one,hs,T_chi h] at hg
  have hz' := congrArg scalar he
  rw [map_mul,map_one] at hz'
  have h' (y) : τ y * scalar (z * (chi y + s * chi (-y))) =
      scalar z * (τ y * scalar (chi y)) + scalar z * scalar s * (τ y * scalar (chi (-y))) := by
    simp only [map_mul,map_add]
    ring
  unfold T
  simp_rw [h']
  rw [finsum_add_distrib ((T_fin τ chi_count.1).fun_mul_right _)
    ((T_fin τ chi_neg_count.1).fun_mul_right _),← mul_finsum,← mul_finsum]
  change scalar z * T τ chi + scalar z * scalar s * T τ (fun y => chi (-y)) = _
  rw [T_chi h,hg,map_mul,map_ofNat]
  linear_combination 7 * scalar z * hz'

def divides (g : Fin 5 → Placement) (τ : Weight) :=
  det g τ ∣ block g τ false - dagger (block g τ true)

theorem divides_of (hp : ∀ y, Pulse (τ y)) (h : trivialSeven τ) {z s : ℂ}
    (hz : z ≠ 0) (hs : τ (-1) = scalar s) (he : s*s = 1) {f : View → ℂ}
    (hf : HasFiniteSupport f) (hr : ∀ v, rows g f v = z * (chi v.2 + s * chi (-v.2))) :
    divides g τ := by
  have eq := eliminate (c := fun y => z * (chi y + s * chi (-y))) hp hf hr
  rw [T_rhs h z s hs he] at eq
  have hu := (isUnit_iff_ne_zero.mpr (mul_ne_zero hz (by norm_num : (14:ℂ) ≠ 0))).map scalar
  exact hu.dvd_mul_right.mp (show det g τ ∣ _ from ⟨_,eq.symm⟩)

theorem odd_divides (hg : L.realizes g) (hp : ∀ y, Pulse (τ y))
    (h : trivialSeven τ) (ho : τ (-1) = -1) : divides g τ :=
  divides_of hp h r_ne (s := -1) (by rw [map_neg,map_one,ho]) (by simp) (finite_U L 1)
    (fun v => (first_rows hg v).trans (rhs_one _))

theorem even_divides (hg : L.realizes g) (hp : ∀ y, Pulse (τ y))
    (h : trivialSeven τ) (ho : τ (-1) = 1) (hv : variation L = 0) : divides g τ :=
  divides_of hp h (mul_ne_zero r_ne r_sq_ne) (s := 1) (by rw [map_one,ho]) (by simp)
    (finite_adjusted L) (adjusted_rows hg hv)

/-- Singular transforms with nonconstant grades lift without the finite-order
classification for seventh roots. -/
theorem balance (hg : L.realizes g) (hne : ¬constantGrades g d) :
    ∃ k : ℕ, block g ((wave d k)^7) false = dagger (block g ((wave d k)^7) true) := by
  have hf : ∃ f, HasFiniteSupport f ∧ f ≠ 0 ∧ (∀ v, rows g f v = 0) ∧
      (variation L ≠ 0 → ∀ b y, f (b,-y) = -f (b,y)) := by
    by_cases hv : variation L = 0
    · obtain ⟨f,hf,hn,he⟩ := L.angular_kernel hg
      exact ⟨f,hf,hn,he,fun h => (h hv).elim⟩
    · exact ⟨variation L,finite_variation _,hv,variation_rows hg,fun _ => odd_variation L⟩
  obtain ⟨f,hf,hn,he,ho⟩ := hf
  obtain ⟨k,hk,ha⟩ := detect_kernel d hf hn he
  have hl := det_seven hg (wave_pulse d k) (wave_at d k) hne hk
  let τ := (wave d k)^7
  have hp (y) : Pulse (τ y) := (wave_pulse d k y).pow 7
  have hd : divides g τ := by
    by_cases hm : τ (-1) = -1
    · exact odd_divides hg hp (seven_trivial _) hm
    · have hsq : τ (-1)^2 = 1^2 := by rw [← map_pow]; simp
      have ht := (sq_eq_sq_iff_eq_or_eq_neg.mp hsq).resolve_right hm
      apply even_divides hg hp (seven_trivial _) ht
      by_contra hv
      exact hm (by simp [τ,MonoidHom.pow_apply,ha (ho hv),Odd.neg_pow (by decide : Odd 7)])
  unfold divides τ at hd
  rw [hl,zero_dvd_iff,sub_eq_zero] at hd
  exact ⟨k,hd⟩

end Hepta.Gr
