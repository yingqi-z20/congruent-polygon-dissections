module

public import Poly.Basic

@[expose] public section

/-! Division of finite-support angular sums by orbit size.

The map y ↦ y^m on the unit circle has exactly m elements in each
nonempty fibre. For odd n, negation and the nth roots of unity together
give the complete fibre of order 2n. -/

noncomputable section
namespace Poly
open Hepta Set Complex Function

def spin (m : ℕ) (x : Circle) (j : Fin m) : Circle :=
  ⟨root m ^ j.val * x, by
    change root m ^ j.val * x ∈ Metric.sphere (0 : ℂ) 1
    rw [Metric.mem_sphere, dist_zero_right]
    simp [root]⟩

private theorem spin_injective {m : ℕ} (hm : 0 < m) (x : Circle) :
    Injective (spin m x) := by
  intro i j h
  have h' : root m ^ i.val * x = root m ^ j.val * x :=
    congrArg (fun z : Circle => (z : ℂ)) h
  exact Fin.ext ((root_primitive hm).pow_inj i.isLt j.isLt
    (mul_right_cancel₀ (Circle.coe_ne_zero x) h'))

open Classical in
/-- The complete fibre of a nonzero power on the unit circle. -/
def circleFiber (m : ℕ) (x : Circle) : Finset Circle := Finset.univ.image (spin m x)

theorem card_circleFiber {m : ℕ} (hm : 0 < m) (x : Circle) :
    (circleFiber m x).card = m := by
  classical
  rw [circleFiber, Finset.card_image_of_injective _ (spin_injective hm x),
    Finset.card_univ, Fintype.card_fin]

theorem mem_circleFiber {m : ℕ} (hm : 0 < m) (x y : Circle) :
    y ∈ circleFiber m x ↔ (y : ℂ)^m = (x : ℂ)^m := by
  classical
  let : NeZero m := ⟨hm.ne'⟩
  rw [circleFiber, Finset.mem_image]
  constructor
  · rintro ⟨i,_,rfl⟩
    change (root m ^ i.val * x)^m = _
    rw [mul_pow, root_pow_n hm, one_mul]
  · intro h
    have he : ((y : ℂ) / x)^m = 1 := by
      rw [div_pow,h,div_self (pow_ne_zero _ (Circle.coe_ne_zero x))]
    obtain ⟨i,hi,hpow⟩ := (root_primitive hm).eq_pow_of_pow_eq_one he
    refine ⟨⟨i,hi⟩,Finset.mem_univ _,Circle.ext ?_⟩
    change root m ^ i * x = (y : ℂ)
    rw [hpow,div_mul_cancel₀ _ (Circle.coe_ne_zero x)]

theorem odd_angular_roots {n : ℕ} (ho : Odd n) (z : ℂ) :
    z^n = 1 ∨ (-z)^n = 1 ↔ z^(2*n) = 1 := by
  rw [ho.neg_pow,neg_eq_iff_eq_neg,pow_mul',sq_eq_one_iff]

open Classical in
theorem angular_constant {n : ℕ} (hn : 0 < n) (ho : Odd n) (c : ℂ) :
    (∑ᶠ y : Circle, if (y:ℂ)^n = 1 ∨ (-(y:ℂ))^n = 1 then c else 0) = (2*n:ℂ)*c := by
  have hm := Nat.mul_pos (show 0 < 2 by decide) hn
  have eq (y : Circle) :
      ((y:ℂ)^n = 1 ∨ (-(y:ℂ))^n = 1) ↔ y ∈ circleFiber (2*n) 1 := by
    rw [odd_angular_roots ho, mem_circleFiber hm, Circle.coe_one, one_pow]
  rw [finsum_eq_sum_of_support_subset _ (s := circleFiber (2*n) 1)]
  · rw [Finset.sum_congr rfl (g := fun _ => c) fun y hy => ite_eq_left ((eq y).mpr hy),
      Finset.sum_const,card_circleFiber hm,nsmul_eq_mul]
    push_cast
    rfl
  · intro y hy
    exact (eq y).mp (by_contra fun h => hy (ite_eq_right h))

/-- Summing a function invariant under all mth roots of unity gives m
times a sum of its values. The subgroup need not be closed under division. -/
theorem circle_divide {m : ℕ} (hm : 0 < m) (B : AddSubgroup ℂ)
    (f : Circle → ℂ) (hf : HasFiniteSupport f)
    (hrot : ∀ u : Circle, (u:ℂ)^m = 1 → ∀ y, f (u*y) = f y)
    (hb : ∀ y, f y ∈ B) : ((∑ᶠ y, f y) / (m:ℂ)) ∈ B := by
  classical
  let p := fun y : Circle => (y : ℂ)^m
  let K := Set.Finite.toFinset hf
  have memK (y : Circle) : y ∈ K ↔ f y ≠ 0 := Set.Finite.mem_toFinset hf
  have eq {x y : Circle} (h : p y = p x) : f y = f x := by
    have hv : (↑(y/x) : ℂ)^m = 1 := by
      rw [Circle.coe_div,div_pow, show (y:ℂ)^m = (x:ℂ)^m from h,
        div_self (pow_ne_zero _ (Circle.coe_ne_zero x))]
    simpa only [div_mul_cancel] using hrot (y/x) hv x
  have hK : ∀ y ∈ K, p y ∈ K.image p := fun y hy => Finset.mem_image_of_mem p hy
  rw [finsum_eq_sum f hf, ← Finset.sum_fiberwise_of_maps_to hK f, Finset.sum_div]
  apply B.sum_mem
  intro z hz
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hz
  have hfib : K.filter (fun y => p y = p x) = circleFiber m x := by
    ext y
    rw [Finset.mem_filter,mem_circleFiber hm]
    exact ⟨fun h => h.2, fun h => ⟨(memK y).mpr ((eq h).trans_ne ((memK x).mp hx)),h⟩⟩
  rw [hfib, Finset.sum_congr rfl (g := fun _ => f x)
      fun y hy => eq ((mem_circleFiber hm x y).mp hy),
    Finset.sum_const,card_circleFiber hm,nsmul_eq_mul,
    mul_div_cancel_left₀ _ (by exact_mod_cast hm.ne')]
  exact hb x

theorem angular_divide {n : ℕ} (hn : 0 < n) (ho : Odd n)
    (B : AddSubgroup ℂ) (f : Circle → ℂ) (hf : HasFiniteSupport f)
    (hs : ∀ y, f (-y) = f y)
    (hrot : ∀ u : Circle, (u:ℂ)^n = 1 → ∀ y, f (u*y) = f y)
    (hb : ∀ y, f y ∈ B) : ((∑ᶠ y, f y) / (2*n:ℂ)) ∈ B := by
  suffices ((∑ᶠ y, f y) / ((2*n:ℕ):ℂ)) ∈ B by simpa using this
  refine circle_divide (by omega) B f hf ?_ hb
  intro u hu y
  rcases (odd_angular_roots ho u).mpr hu with h | h
  · exact hrot u h y
  · have hneg : (↑(-u):ℂ)^n = 1 := by rw [Circle.coe_neg]; exact h
    have e : (-u)*y = -(u*y) := Circle.ext (by simp [Circle.coe_mul, Circle.coe_neg])
    rw [← hs (u*y), ← e, hrot _ hneg]

end Poly
