module
public import Hepta.BoundaryMoments
public import Hepta.Frobenius

@[expose] public section
noncomputable section
namespace Hepta.Rot
open Finset Function

variable {u : Fin 5 → Circle} {a g : Circle → ℂ} {c s : ℂ}

theorem pair_zero (hg : Null (fun i => (u i)^7) g) (ha : HasFiniteSupport a) :
    ∑ᶠ y : Circle, (∑ i, a (y * u i)) * g ((y⁻¹)^7) = 0 := by
  have hf (i) (_ : i ∈ univ) : HasFiniteSupport (fun y => a (y * u i) * g ((y⁻¹)^7)) :=
    (HasFiniteSupport.comp_of_injective (f := a) (g := Equiv.mulRight (u i))
      (Equiv.mulRight _).injective ha).fun_mul_left _
  have h (i) : (∑ᶠ y : Circle, a (y * u i) * g ((y⁻¹)^7)) =
      ∑ᶠ y : Circle, a y * g (y⁻¹^7 * (u i)^7) := by
    rw [← finsum_comp_equiv (Equiv.mulRight (u i)⁻¹)]
    simp only [Equiv.coe_mulRight,inv_mul_cancel_right, mul_inv_rev,
      inv_inv,mul_pow,mul_comm ((u i)^7)]
  simp_rw [sum_mul]
  rw [finsum_sum_comm univ _ hf]
  simp_rw [h]
  rw [sum_finsum_comm univ (fun i y => a y * g (y⁻¹^7 * (u i)^7))
    (fun _ _ => ha.fun_mul_left _)]
  simp only [← mul_sum,hg _,mul_zero,finsum_zero]

theorem pair (hg : Null (fun i => (u i)^7) g) (ha : HasFiniteSupport a)
    (e : ∀ y, ∑ i, a (y * u i) = c * (chi y + s * chi (-y))) (hc : c ≠ 0) :
    g 1 + s * g (-1) = 0 := by
  have h := pair_zero hg ha
  have h' (y : Circle) : (∑ i, a (y * u i)) * g ((y⁻¹)^7) =
      chi y * (c * g 1) + chi (-y) * (c * s * g (-1)) := by
    have e₁ : chi y * g ((y⁻¹)^7) = chi y * g 1 := by
      by_cases hy : y^7 = 1 <;> simp [chi_ite,hy,inv_pow]
    have e₂ : chi (-y) * g ((y⁻¹)^7) = chi (-y) * g (-1) := by
      by_cases hy : (-y)^7 = 1
      · have hy' : y^7 = -1 := by
          rw [Odd.neg_pow (by decide : Odd 7)] at hy
          exact neg_eq_iff_eq_neg.mp hy
        rw [inv_pow,hy',inv_neg,inv_one]
      · simp [chi_ite,hy]
    rw [e]
    linear_combination c * e₁ + c*s * e₂
  simp_rw [h'] at h
  rw [finsum_add_distrib (chi_count.1.fun_mul_left (fun _ => c * g 1))
    (chi_neg_count.1.fun_mul_left (fun _ => c * s * g (-1))),
    ← finsum_mul,← finsum_mul,chi_count.2,chi_neg_count.2] at h
  apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (7:ℂ) ≠ 0) hc)
  linear_combination h

def r : Circle := ⟨root 7,by
  change root 7 ∈ Metric.sphere (0:ℂ) 1
  rw [Metric.mem_sphere,dist_zero_right,root,cis_norm]⟩

theorem r_seven : r^7 = 1 := by
  apply Circle.ext; rw [Circle.coe_pow,Circle.coe_one]
  exact (root_primitive (by decide : 0 < 7)).pow_eq_one

theorem r_ne : root 7 - 1 ≠ 0 :=
  sub_ne_zero.mpr ((root_primitive (by decide : 0 < 7)).ne_one (by decide))

theorem r_sq_ne : root 7 ^ 2 - 1 ≠ 0 :=
  sub_ne_zero.mpr ((root_primitive (by decide : 0 < 7)).pow_ne_one_of_pos_of_lt (by decide) (by decide))

theorem chi_period (y : Circle) : chi (r * y) = chi y := by
  have h : (r * y) ^ 7 = y ^ 7 := by rw [mul_pow,r_seven,one_mul]
  rw [chi_ite,chi_ite,h]

theorem rhs_period (k : ℕ) (y : Circle) : rhs k (r * y) = rhs k y := by
  rw [rhs,chi_period,← mul_neg,chi_period]; rfl

theorem rhs_one (y : Circle) : rhs 1 y = (root 7 - 1) * (chi y + (-1) * chi (-y)) := by
  simp [rhs]

theorem rhs_two (y : Circle) : rhs 2 y = (root 7 ^ 2 - 1) * (chi y + 1 * chi (-y)) := by
  simp [rhs]

variable {L : Layout 7} {t : Fin 5 → ℂ}

theorem first_pair (h : L.realizes (D u t)) (hg : Null (fun i => (u i)^7) g) :
    g 1 = g (-1) := by
  have e := pair hg (finite_A L.shape 1) (fun y => (first h y).trans (rhs_one y)) r_ne
  simpa [← sub_eq_add_neg,sub_eq_zero] using e

theorem no_odd (h : L.realizes (D u t)) (ha : HasFiniteSupport a) (he : Null u a)
    (ho : ∀ y, a (-y) = -a y) : a = 0 := by
  by_contra hn
  obtain ⟨g,hl,hg,hg'⟩ := seventh_kernel (O := True) ha hn he (fun _ => ho)
  exact hl (self_eq_neg.mp ((first_pair h hg).trans (hg' trivial 1)))

theorem first_period (h : L.realizes (D u t)) (y : Circle) :
    A L.P 1 (r * y) = A L.P 1 y := by
  let a := fun z => A L.P 1 (r * z) - A L.P 1 z
  have ha := finite_A L.shape 1
  have hf : HasFiniteSupport a :=
    (HasFiniteSupport.comp_of_injective (f := A L.P 1) (g := Equiv.mulLeft r)
      (Equiv.mulLeft _).injective ha).fun_sub ha
  have he : Null u a := by
    intro z; unfold a
    simp only [← mul_assoc,sum_sub_distrib,first h,rhs_period,sub_self]
  have ho (z) : a (-z) = -a z := by
    unfold a; rw [mul_neg,odd_A L.shape,odd_A L.shape]; abel
  exact sub_eq_zero.mp (congrFun (no_odd h hf he ho) y)

theorem second_pair (h : L.realizes (D u t)) (hg : Null (fun i => (u i)^7) g) :
    g 1 + g (-1) = 0 := by
  let a := fun z => root 7 * A L.P 2 z - A L.P 2 (r * z)
  have ha := finite_A L.shape 2
  have hf : HasFiniteSupport a := (ha.fun_mul_right (fun _ => root 7)).fun_sub
    (HasFiniteSupport.comp_of_injective (f := A L.P 2) (g := Equiv.mulLeft r)
      (Equiv.mulLeft _).injective ha)
  have e (y : Circle) : ∑ i, a (y * u i) = (root 7 - 1) * (root 7^2 - 1) *
      (chi y + 1 * chi (-y)) := by
    have e' := second h (r * y)
    have eq (i) : 2 * (↑(r * y) * t i) * A L.P 1 (r * y * u i) =
        root 7 * (2 * ((y:ℂ) * t i) * A L.P 1 (y * u i)) := by
      rw [mul_assoc r y,first_period h,Circle.coe_mul,show (r:ℂ) = root 7 from rfl]; ring
    simp_rw [eq,← mul_sum,rhs_period] at e'
    unfold a
    simp only [← mul_assoc r y,sum_sub_distrib,← mul_sum]
    rw [mul_assoc (root 7 - 1),← rhs_two]
    linear_combination root 7 * second h y - e'
  simpa using pair hg hf e (mul_ne_zero r_ne r_sq_ne)

end Hepta.Rot
