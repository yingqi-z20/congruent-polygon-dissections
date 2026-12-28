module
public import Hepta.CornerSlot

@[expose] public section
noncomputable section
namespace Hepta.Q42
open Complex
open scoped ComplexConjugate

open Set
variable {ρ x y : ℂ}


namespace Compass
variable (h : Compass ρ)
include h

theorem neighbor_root (f : Fin 7 → ℂ) (hf : ∀ i, ‖f i‖=1)
    (hd : Pairwise fun i j => 2*|(ρ^3).im| ≤ ‖f i-f j‖) (i : Fin 7) :
    ∃ j, f j=ρ^6*f i := by
  let g := fun j => f j/f i
  have hn (j) : ‖g j‖=1 := by unfold g;rw [norm_div,hf,hf,div_one]
  choose t ht using fun j => h.slot_exists (hn j)
  have hi : Function.Injective t := by
    intro j k he
    by_contra hh
    have hw := h.same_slot (hn j) (hn k) (ht j) (he.symm ▸ ht k)
    unfold g at hw
    rw [← sub_div,norm_div,hf,div_one] at hw
    exact hw.not_ge (hd hh)
  obtain ⟨j,hj⟩ := (Finite.injective_iff_surjective.mp hi) (6 : Fin 7)
  have hw := ht j
  rw [hj] at hw
  have hh : f i ≠ 0 := norm_ne_zero_iff.mp (by rw [hf];exact one_ne_zero)
  refine ⟨j,?_⟩
  rcases hw with he|he
  · change ρ^36*(f j/f i)=1 at he
    have ht' := congrArg (fun z => ρ^6*z) he
    simp only [← mul_assoc,← pow_add,show 6+36=42 by decide,h.prim.pow_eq_one,one_mul,mul_one] at ht'
    exact (div_eq_iff hh).mp ht'
  change (ρ^3).re < (ρ^39*g j).re at he
  have hi' : g i=1 := div_self hh
  have hne : i≠j := by
    intro e
    rw [← e,hi',mul_one,h.reverse 39 3 rfl,conj_re] at he
    exact lt_irrefl _ he
  have hx := h.short (x:=ρ^39*g i) (y:=ρ^39*g j)
    (by rw [norm_mul,h.un,hn,mul_one]) (by rw [norm_mul,h.un,hn,mul_one])
    (by rw [hi',mul_one,h.reverse 39 3 rfl,conj_re]) he
  rw [← mul_sub,norm_mul,h.un,one_mul] at hx
  unfold g at hx
  rw [← sub_div,norm_div,hf,div_one] at hx
  exact (hx.not_ge (hd hne)).elim

theorem full_net (f : Fin 7 → ℂ) (hf : ∀ i, ‖f i‖=1)
    (hd : Pairwise fun i j => 2*|(ρ^3).im| ≤ ‖f i-f j‖) (i j : Fin 7) :
    (f i)^7=(f j)^7 := by
  have he (k : ℕ) : ∃ l, f l = (ρ^6)^k*f j := by
    induction k with
    | zero => exact ⟨j, by simp⟩
    | succ k ih =>
      obtain ⟨l,hl⟩ := ih
      obtain ⟨a,ha⟩ := h.neighbor_root f hf hd l
      exact ⟨a,by rw [ha,hl,pow_succ' _ k,mul_assoc]⟩
  choose t ht using fun k : Fin 7 => he k.val
  have hi : Function.Injective t := by
    intro k l hkl
    have hh := ht k
    rw [hkl,ht] at hh
    exact Fin.ext (h.seventh.pow_inj k.isLt l.isLt
      (mul_right_cancel₀ (norm_ne_zero_iff.mp (by rw [hf];exact one_ne_zero)) hh.symm))
  obtain ⟨k,rfl⟩ := (Finite.injective_iff_surjective.mp hi) i
  rw [ht,mul_pow,pow_right_comm _ _ 7,h.seventh.pow_eq_one,one_pow,one_mul]

end Compass
end Hepta.Q42

