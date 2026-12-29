module
public import Hepta.HighDiagram

@[expose] public section
noncomputable section
namespace Hepta.Mirror.Hub
open Complex Jet
open scoped ComplexConjugate

open Gr Finset
variable (M : Hub) {j k : ℕ}

theorem power_ne (j) : M.power j ≠ 0 := pow_ne_zero _ (Circle.coe_ne_zero _)
theorem unit (j) : M.power j * conj (M.power j) = 1 := by
  rw [power,map_pow,← inv_eq_conj (Circle.norm_coe _),inv_pow]
  exact mul_inv_cancel₀ (M.power_ne j)

theorem angles (j) (d : Bool) : M.power j * M.F.component j d=M.center j d := by
  have he : Function.Surjective M.pos := by
    intro i
    rcases M.cover i with rfl|rfl|rfl
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩
    · exact ⟨2,rfl⟩
  let e := Equiv.ofBijective M.pos (Finite.surjective_iff_bijective.mp he)
  rw [Frame.component,← Equiv.sum_comp e,Fin.sum_univ_three]
  change _ * (((if (M.F.P M.x).rev=d then (M.F.u M.x:ℂ)^j else 0) +
    (if (M.F.P M.y).rev=d then (M.F.u M.y:ℂ)^j else 0))+
    (if M.rev=d then (M.F.u M.z:ℂ)^j else 0)) = _
  have hu (i) : M.power j * (M.F.u i:ℂ)^j = ((M.F.u i/M.F.u M.z:Circle):ℂ)^j := by
    rw [power,u,Circle.coe_inv,← mul_pow,Circle.coe_div,div_eq_mul_inv,mul_comm]
  cases d <;> cases hr : M.rev <;>
    simp [center,M.first,M.second,hr,mul_add,hu,a,b]

theorem scaled (j d) :
    swapConj d (M.D.sumAt j d) = M.power j * swapConj d (M.F.D.sumAt j d) := by
  rw [M.rows,M.F.parts,mul_add,mul_one,M.angles]

theorem coincide : M.F.D.agrees j ↔ M.center j false = M.center j true := by
  rw [M.F.eq_parts,← M.angles,← M.angles,mul_right_inj' (M.power_ne _)]

theorem sing : M.D.Sing j ↔ M.F.D.Sing j := by
  have hf := M.scaled j false
  have ht := M.scaled j true
  rw [swapConj_false,swapConj_false] at hf
  rw [swapConj_true,swapConj_true] at ht
  have hh := congrArg (starRingEnd ℂ) ht
  rw [conj_conj,map_mul,conj_conj] at hh
  rw [M.D.sing_iff,M.F.D.sing_iff,hf,ht,hh,map_mul]
  have h (x y : ℂ) : M.power j*x*(conj (M.power j)*y) = x*y := by
    rw [mul_mul_mul_comm,M.unit,one_mul]
  rw [h,mul_comm (conj (M.power j) * _),h,mul_comm (M.F.D.sumAt j true)]

theorem pivot (hs : M.F.D.Sing j) : M.D.sumAt j true ≠ 0 := by
  have ht := M.scaled j true
  rw [swapConj_true,swapConj_true] at ht
  intro he
  rw [he,map_zero] at ht
  exact (mul_ne_zero (M.power_ne _) ((map_ne_zero_iff _ (RingHom.injective _)).mpr
    (M.F.pivot hs))) ht.symm

end Hepta.Mirror.Hub

