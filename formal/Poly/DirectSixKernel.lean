/- Adapted from ../../heptagon5/formal/Hepta/Pairing.lean.
   See ../../heptagon5/formal/NOTICE and ../../heptagon5/formal/LICENSE.
   Pair directly with power characters of the circle. The second equation
   is used only when the finite-support angular kernel has no odd vector. -/
module

public import Poly.DirectSixKernelMoments
public import Poly.DirectSixKernelStep

@[expose] public section

noncomputable section
namespace Poly.DirectSix.Moment
open Hepta Finset Function

variable {n : ℕ} {u : Fin 6 → Circle} {a g : Circle → ℂ} {c s : ℂ}

theorem pair_zero (hg : ∀ y, ∑ i, g (y * (u i)^n) = 0) (ha : HasFiniteSupport a) :
    ∑ᶠ y : Circle, (∑ i, a (y * u i)) * g ((y⁻¹)^n) = 0 := by
  have hf (i) (_ : i ∈ univ) : HasFiniteSupport (fun y => a (y * u i) * g ((y⁻¹)^n)) :=
    (HasFiniteSupport.comp_of_injective (f := a) (g := Equiv.mulRight (u i))
      (Equiv.mulRight _).injective ha).fun_mul_left _
  have h (i) : (∑ᶠ y : Circle, a (y * u i) * g ((y⁻¹)^n)) =
      ∑ᶠ y : Circle, a y * g (y⁻¹^n * (u i)^n) := by
    rw [← finsum_comp_equiv (Equiv.mulRight (u i)⁻¹)]
    simp only [Equiv.coe_mulRight,inv_mul_cancel_right, mul_inv_rev,
      inv_inv,mul_pow,mul_comm ((u i)^n)]
  simp_rw [sum_mul]
  rw [finsum_sum_comm univ _ hf]
  simp_rw [h]
  rw [sum_finsum_comm univ (fun i y => a y * g (y⁻¹^n * (u i)^n))
    (fun _ _ => ha.fun_mul_left _)]
  simp only [← mul_sum,hg _,mul_zero,finsum_zero]

theorem pair (ho : Odd n) (hg : ∀ y, ∑ i, g (y * (u i)^n) = 0) (ha : HasFiniteSupport a)
    (e : ∀ y, ∑ i, a (y * u i) = c * (chi n y + s * chi n (-y))) (hc : c ≠ 0) :
    g 1 + s * g (-1) = 0 := by
  have h := pair_zero hg ha
  have h' (y : Circle) : (∑ i, a (y * u i)) * g ((y⁻¹)^n) =
      chi n y * (c * g 1) + chi n (-y) * (c * s * g (-1)) := by
    have e₁ : chi n y * g ((y⁻¹)^n) = chi n y * g 1 := by
      by_cases hy : y^n = 1 <;> simp [chi_ite,hy,inv_pow]
    have e₂ : chi n (-y) * g ((y⁻¹)^n) = chi n (-y) * g (-1) := by
      by_cases hy : (-y)^n = 1
      · have hy' : y^n = -1 := by
          rw [Odd.neg_pow ho] at hy
          exact neg_eq_iff_eq_neg.mp hy
        rw [inv_pow,hy',inv_neg,inv_one]
      · simp [chi_ite,hy]
    rw [e]
    linear_combination c * e₁ + c*s * e₂
  simp_rw [h'] at h
  rw [finsum_add_distrib ((chi_count ho.pos).1.fun_mul_left (fun _ => c * g 1))
    ((chi_neg_count ho.pos).1.fun_mul_left (fun _ => c * s * g (-1))),
    ← finsum_mul,← finsum_mul,(chi_count ho.pos).2,(chi_neg_count ho.pos).2] at h
  apply mul_left_cancel₀ (mul_ne_zero (by exact_mod_cast ho.pos.ne' : (n:ℂ) ≠ 0) hc)
  linear_combination h


theorem pair_power {j : ℕ} (ho : Odd n) (hz : ∑ i, (u i : ℂ)^(n*j) = 0)
    (ha : HasFiniteSupport a)
    (e : ∀ y, ∑ i, a (y * u i) = c * (chi n y + s * chi n (-y))) (hc : c ≠ 0) :
    1 + s * (-1:ℂ)^j = 0 := by
  let g := fun y : Circle => (y:ℂ)^j
  have hg (y : Circle) : ∑ i, g (y * (u i)^n) = 0 := by
    simp only [g,Circle.coe_mul,Circle.coe_pow,mul_pow,← pow_mul,← mul_sum,hz,mul_zero]
  simpa [g] using pair ho hg ha e hc

def r (n : ℕ) : Circle := ⟨root n,by
  change root n ∈ Metric.sphere (0:ℂ) 1
  rw [Metric.mem_sphere,dist_zero_right,root,cis_norm]⟩

theorem r_pow (hn : 0 < n) : r n ^ n = 1 := by
  apply Circle.ext; rw [Circle.coe_pow,Circle.coe_one]
  exact (root_primitive hn).pow_eq_one

theorem r_ne (hn : 5 ≤ n) : root n - 1 ≠ 0 :=
  sub_ne_zero.mpr ((root_primitive (show 0 < n by omega)).ne_one (by omega))

theorem r_sq_ne (hn : 5 ≤ n) : root n ^ 2 - 1 ≠ 0 :=
  sub_ne_zero.mpr ((root_primitive (show 0 < n by omega)).pow_ne_one_of_pos_of_lt (by decide) (by omega))

theorem chi_period (hn : 0 < n) (y : Circle) : chi n (r n * y) = chi n y := by
  have h : (r n * y) ^ n = y ^ n := by rw [mul_pow,r_pow hn,one_mul]
  rw [chi_ite,chi_ite,h]

theorem rhs_period (hn : 0 < n) (k : ℕ) (y : Circle) : rhs n k (r n * y) = rhs n k y := by
  rw [rhs,chi_period hn,← mul_neg,chi_period hn]; rfl

theorem rhs_one (y : Circle) : rhs n 1 y = (root n - 1) * (chi n y + (-1) * chi n (-y)) := by
  simp [rhs]

theorem rhs_two (y : Circle) : rhs n 2 y = (root n ^ 2 - 1) * (chi n y + 1 * chi n (-y)) := by
  simp [rhs]

variable {D : Dissection n 6} {t : Fin 6 → ℂ}

/-- First moments rule out every odd multiple of n. -/
theorem odd_nonzero (hn : 5 ≤ n) (ho : Odd n) (h : ∀ i z, D.f i z = (u i:ℂ)*z+t i)
    (j : ℕ) (hj : Odd j) : ∑ i, (u i : ℂ)^(n*j) ≠ 0 := by
  intro hz
  have e := pair_power ho hz (finite_A hn D.shape 1)
    (fun y => (first hn h y).trans (rhs_one y)) (r_ne hn)
  norm_num [hj.neg_one_pow] at e

def OddKernel (u : Fin 6 → Circle) : Prop :=
  ∃ a : Circle → ℂ, HasFiniteSupport a ∧ a ≠ 0 ∧
    (∀ y, ∑ i, a (y*u i) = 0) ∧ (∀ y, a (-y) = -a y)

theorem first_period (hn : 5 ≤ n) (h : ∀ i z, D.f i z = (u i:ℂ)*z+t i)
    (hno : ¬ OddKernel u) (y : Circle) :
    A n D.P 1 (r n * y) = A n D.P 1 y := by
  let a := fun z => A n D.P 1 (r n * z) - A n D.P 1 z
  have ha := finite_A hn D.shape 1
  have hf : HasFiniteSupport a :=
    (HasFiniteSupport.comp_of_injective (f := A n D.P 1) (g := Equiv.mulLeft (r n))
      (Equiv.mulLeft _).injective ha).fun_sub ha
  have he (z : Circle) : ∑ i, a (z*u i) = 0 := by
    unfold a
    simp only [← mul_assoc,sum_sub_distrib,first hn h,rhs_period (by omega : 0 < n),sub_self]
  have ho (z) : a (-z) = -a z := by
    unfold a; rw [mul_neg,odd_A hn D.shape,odd_A hn D.shape]; abel
  have hz : a = 0 := by
    by_contra hh
    exact hno ⟨a,hf,hh,he,ho⟩
  exact sub_eq_zero.mp (congrFun hz y)

/-- Subtract the rotated second-moment equation. Its translation terms
cancel by first_period. This rules out the even multiples as well. -/
theorem even_nonzero (hn : 5 ≤ n) (ho : Odd n) (h : ∀ i z, D.f i z = (u i:ℂ)*z+t i)
    (hno : ¬ OddKernel u) (j : ℕ) (hj : Even j) : ∑ i, (u i : ℂ)^(n*j) ≠ 0 := by
  let a := fun z => root n * A n D.P 2 z - A n D.P 2 (r n * z)
  have ha := finite_A hn D.shape 2
  have hf : HasFiniteSupport a := (ha.fun_mul_right (fun _ => root n)).fun_sub
    (HasFiniteSupport.comp_of_injective (f := A n D.P 2) (g := Equiv.mulLeft (r n))
      (Equiv.mulLeft _).injective ha)
  have e (y : Circle) : ∑ i, a (y * u i) = (root n - 1) * (root n^2 - 1) *
      (chi n y + 1 * chi n (-y)) := by
    have e' := second hn h (r n * y)
    have eq (i) : 2 * (↑(r n * y) * t i) * A n D.P 1 (r n * y * u i) =
        root n * (2 * ((y:ℂ) * t i) * A n D.P 1 (y * u i)) := by
      rw [mul_assoc (r n) y,first_period hn h hno,Circle.coe_mul,show (r n:ℂ) = root n from rfl]
      ring
    simp_rw [eq,← mul_sum,rhs_period ho.pos] at e'
    unfold a
    simp only [← mul_assoc (r n) y,sum_sub_distrib,← mul_sum]
    rw [mul_assoc (root n - 1),← rhs_two]
    linear_combination root n * second hn h y - e'
  intro hz
  have he := pair_power ho hz hf e (mul_ne_zero (r_ne hn) (r_sq_ne hn))
  norm_num [hj.neg_one_pow] at he

end Poly.DirectSix.Moment

namespace Poly.DirectSix
open Hepta Moment

/-- Existential form of the angular obstruction. Prefer an odd vector
when one exists. In its absence the nonvanishing holds for every j. -/
theorem modes {n : ℕ} (D : Dissection n 6) (hn : 5 ≤ n) (ho : Odd n) (h3 : ¬3 ∣ n)
    (u : Fin 6 → Circle) (t : Fin 6 → ℂ) (hf : ∀ i z, D.f i z = (u i:ℂ)*z+t i) :
    ∃ (O : Prop) (f : Circle → ℂ), Function.HasFiniteSupport f ∧ f ≠ 0 ∧
      (∀ y, ∑ i, f (y*u i) = 0) ∧ (O → ∀ y, f (-y) = -f y) ∧
      (∀ j : ℕ, (O → Odd j) → ∑ i, (u i : ℂ)^(n*j) ≠ 0) := by
  by_cases hk : OddKernel u
  · obtain ⟨a,ha,hne,he,hodd⟩ := hk
    exact ⟨True,a,ha,hne,he,fun _ => hodd,fun j hj => odd_nonzero hn ho hf j (hj trivial)⟩
  obtain ⟨a,ha,hne,he⟩ := angular_kernel D hn ho h3 u t hf
  refine ⟨False,a,ha,hne,he,False.elim,fun j _ => ?_⟩
  rcases Nat.even_or_odd j with hj|hj
  · exact even_nonzero hn ho hf hk j hj
  · exact odd_nonzero hn ho hf j hj

end Poly.DirectSix
