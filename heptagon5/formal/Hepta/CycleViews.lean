module
public import Hepta.FiniteAngles
public import Hepta.Directions
public import Hepta.SevenRank

@[expose] public section
noncomputable section
namespace Hepta
open Function Finset Complex

def turns (m : ℕ) : Subgroup Circle where
  carrier := {x | x^m = 1}
  one_mem' := one_pow _
  mul_mem' x y := by simp only [Set.mem_ofPred_eq] at x y ⊢; rw [mul_pow,x,y,mul_one]
  inv_mem' x := by simp only [Set.mem_ofPred_eq] at x ⊢; rw [inv_pow,x,inv_one]

abbrev Cycle (m : ℕ) := ↥(turns m)
abbrev Deck (m : ℕ) := Bool × Cycle m

namespace Cycle
variable {m : ℕ}

def basic (hm : 0 < m) (j : ℕ) : Cycle m := by
  let u : Circle := ⟨root m ^ j,by
    change root m ^ j ∈ Metric.sphere (0:ℂ) 1
    rw [Metric.mem_sphere,dist_zero_right,Complex.norm_pow,root,cis_norm,one_pow]⟩
  have he : u ^ m = 1 := Circle.ext (by rw [Circle.coe_pow,Circle.coe_one]; exact root_pow_n hm j)
  exact ⟨u,he⟩

theorem all_powers (hm : 0 < m) : Bijective (fun i : Fin m => basic hm i.val) := by
  let : NeZero m := ⟨hm.ne'⟩
  have hr := root_primitive hm
  constructor
  · intro i j he
    exact Fin.ext (hr.pow_inj i.isLt j.isLt (congrArg (fun v : Cycle m => (v.val:ℂ)) he))
  · intro x
    have hx : (x.val:ℂ)^m = 1 := by rw [← Circle.coe_pow,show x.val^m = 1 from x.property,Circle.coe_one]
    obtain ⟨j,hj,he⟩ := hr.eq_pow_of_pow_eq_one hx
    exact ⟨⟨j,hj⟩,Subtype.ext (Circle.ext he)⟩

def index (hm : 0 < m) : Fin m ≃ Cycle m := Equiv.ofBijective _ (all_powers hm)

instance (m : ℕ) [NeZero m] : Fintype (Cycle m) :=
  Fintype.ofEquiv (Fin m) (index (NeZero.pos m))

@[simp] theorem card (m) [NeZero m] : Fintype.card (Cycle m) = m :=
  (Fintype.card_congr (index (NeZero.pos m))).symm.trans (Fintype.card_fin _)

theorem powers (x : Cycle m) : x.val ^ m = 1 := x.property

def plus (y : Circle) : Mass := hit 7 y 0

theorem plus_active {y : Circle} (h : weight (plus y) ≠ 0) : y ^ 7 = 1 := by
  by_contra hn
  have he : (y:ℂ)^7 ≠ 1 := by rw [← Circle.coe_pow,← Circle.coe_one]; exact Circle.coe_injective.ne hn
  simp [plus,hit,he] at h

theorem plus_zero {y : Circle} (h : y ^ 7 ≠ 1) : plus y = 0 := by
  have he : (y:ℂ)^7 ≠ 1 := by rw [← Circle.coe_pow,← Circle.coe_one]; exact Circle.coe_injective.ne h
  simp [plus,hit,he]

open Classical in
theorem mark_sum [NeZero m] (h7 : 7 ∣ m) (y : Circle) :
    (∑ v : Cycle m, weight (plus (v.val*y))) = if y^m = 1 then 7 else 0 := by
  classical
  split
  · next h =>
    let ι := fun v : Cycle m => v.val * y
    have hi : Injective ι := (Equiv.mulRight y).injective.comp Subtype.val_injective
    have hs : support (fun u : Circle => weight (hit 7 u 0)) ⊆ ↑(univ.image ι) := by
      intro u hu
      have he : u ^ m = 1 :=
        (orderOf_dvd_iff_pow_eq_one.mp ((orderOf_dvd_iff_pow_eq_one.mpr (plus_active hu)).trans h7))
      exact mem_image.mpr ⟨⟨u/y,by change (u/y)^m = 1; rw [div_pow,he,h,div_eq_one]⟩,
        mem_univ _,div_mul_cancel ..⟩
    have he := (hit_count (by decide) (root_primitive (show 0 < 7 by decide)) (fun _ => 0)).2
    rw [finsum_eq_sum_of_support_subset _ hs,Finset.sum_image hi.injOn] at he
    exact he
  · next h =>
    apply sum_eq_zero
    intro v _
    by_contra hn
    have he := orderOf_dvd_iff_pow_eq_one.mp ((orderOf_dvd_iff_pow_eq_one.mpr (plus_active hn)).trans h7)
    rw [mul_pow,powers,one_mul] at he
    exact h he

end Cycle
end Hepta
