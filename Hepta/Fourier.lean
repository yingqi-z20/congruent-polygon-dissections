module
public import Hepta.RankTheorem

@[expose] public section
noncomputable section
namespace Hepta
open Function Finset Matrix Module Complex
open scoped ComplexConjugate

namespace Cycle
variable {m : ℕ} [NeZero m]

def fourier (k : ℕ) : (Cycle m → ℂ) →ₗ[ℂ] ℂ where
  toFun f := ∑ x, f x * (x.val:ℂ)^k
  map_add' _ _ := by simp [add_mul,sum_add_distrib]
  map_smul' _ _ := by simp [mul_sum,mul_assoc]

theorem shift (k : ℕ) (f : Cycle m → ℂ) (a : Cycle m) :
    fourier k (fun x => f (x*a)) = ((a.val:ℂ)^k)⁻¹ * fourier k f := by
  change ∑ x, f (x*a) * (x.val:ℂ)^k = _ * ∑ x, f x * (x.val:ℂ)^k
  rw [← Equiv.sum_comp (Equiv.mulRight a⁻¹) (fun x => f (x*a) * (x.val:ℂ)^k),mul_sum]
  apply sum_congr rfl
  intro x _
  simp only [Equiv.coe_mulRight,inv_mul_cancel_right,Subgroup.coe_mul,Subgroup.coe_inv,
    Circle.coe_mul,Circle.coe_inv,mul_pow,inv_pow]
  ac_rfl

theorem separate (f : Cycle m → ℂ) (h : ∀ k : Fin m, fourier k.val f = 0) : f = 0 := by
  let c := index (NeZero.pos m)
  have hi : Injective (fun i => ((c i).val:ℂ)) :=
    Circle.coe_injective.comp (Subtype.val_injective.comp c.injective)
  have hz : (fun i => f (c i)) = 0 := by
    apply Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero hi
    intro j
    exact (c.sum_comp (fun x => f x * (x.val:ℂ)^j.val)).trans (h j)
  funext x
  obtain ⟨i,rfl⟩ := c.surjective x
  exact congrFun hz i

end Cycle

namespace Diagram
open Gr Num Hepta.Cycle
variable {g : Fin 5 → Placement} {m : ℕ} [NeZero m] (D : Diagram g m)

def values (i : Fin 5) : ℂ := (D.coeff i).val

def sumAt (k : ℕ) (b : Bool) := ∑ i ∈ part g b, (D.values i)^k

def Sing (k : ℕ) := sqSum (part g false) (raise D.values k) =
    sqSum (part g true) (raise D.values k)

def Double (k : ℕ) := D.sumAt k false = 0 ∧ D.sumAt k true = 0

omit [NeZero m] in
theorem val_pow (i) : D.values i ^ m = 1 := by
  rw [values,← Circle.coe_pow,powers,Circle.coe_one]

omit [NeZero m] in
theorem sing_iff (k : ℕ) : D.Sing k ↔
    D.sumAt k false * conj (D.sumAt k false) = D.sumAt k true * conj (D.sumAt k true) := by
  have hc (i) : conj (D.values i ^ k) = (D.values i ^ k)⁻¹ :=
    (inv_eq_conj (by rw [norm_pow,values,Circle.norm_coe,one_pow])).symm
  simp only [Sing,sqSum,raise,sumAt,map_sum,hc]

def coord (k : ℕ) (b : Bool) : (Deck m → ℂ) →ₗ[ℂ] ℂ :=
  (fourier k).comp (LinearMap.pi (fun y => LinearMap.proj (b,y)))

theorem rows {f : Deck m → ℂ} (hf : D.angular ℂ *ᵥ f = 0) (k : ℕ) :
    conj (D.sumAt k false) * coord k false f + conj (D.sumAt k true) * coord k true f = 0 ∧
    D.sumAt k true * coord k false f + D.sumAt k false * coord k true f = 0 := by
  have hr (b : Bool) : ∑ i, fourier k (fun x : Cycle m => f (D.perm i (b,x))) = 0 := by
    rw [← map_sum]
    have h : ∑ i, (fun x : Cycle m => f (D.perm i (b,x))) = 0 := by
      funext x
      rw [Finset.sum_apply,← angular_apply,hf]
      rfl
    rw [h,map_zero]
  have hp (i) : ((D.coeff i).val:ℂ)^k = D.values i ^ k := rfl
  have hc (i) : conj (D.values i ^ k) = (D.values i ^ k)⁻¹ :=
    (inv_eq_conj (by rw [norm_pow,values,Circle.norm_coe,one_pow])).symm
  constructor
  · refine Eq.trans ?_ (hr false)
    rw [split_sum g]
    simp only [sumAt,map_sum,hc,sum_mul]
    congr 1
    · apply sum_congr rfl
      intro i hi
      simp only [perm,Equiv.prodShear,Equiv.coe_fn_mk,mem_part.mp hi,ite_false,Bool.false_eq_true,
        Equiv.refl_apply,Equiv.coe_mulRight]
      exact (Cycle.shift k (fun x => f (false,x)) (D.coeff i)).symm
    · apply sum_congr rfl
      intro i hi
      simp only [perm,Equiv.prodShear,Equiv.coe_fn_mk,mem_part.mp hi,ite_true,ite_false,
        Bool.false_eq_true,Equiv.swap_apply_left,Equiv.coe_mulRight]
      exact (Cycle.shift k (fun x => f (true,x)) (D.coeff i)).symm
  · refine Eq.trans ?_ (hr true)
    rw [split_sum g,add_comm (D.sumAt .. * _)]
    simp only [sumAt,sum_mul]
    congr 1
    · apply sum_congr rfl
      intro i hi
      simp only [perm,Equiv.prodShear,Equiv.coe_fn_mk,mem_part.mp hi,ite_false,ite_true,
        Bool.false_eq_true,Equiv.refl_apply,Equiv.coe_mulRight]
      simpa only [Subgroup.coe_inv,Circle.coe_inv,inv_pow,inv_inv,hp] using!
        (Cycle.shift k (fun x => f (true,x)) (D.coeff i)⁻¹).symm
    · apply sum_congr rfl
      intro i hi
      simp only [perm,Equiv.prodShear,Equiv.coe_fn_mk,mem_part.mp hi,ite_true,
        Equiv.swap_apply_right,Equiv.coe_mulRight]
      simpa only [Subgroup.coe_inv,Circle.coe_inv,inv_pow,inv_inv,hp] using!
        (Cycle.shift k (fun x => f (false,x)) (D.coeff i)⁻¹).symm

end Diagram
end Hepta

