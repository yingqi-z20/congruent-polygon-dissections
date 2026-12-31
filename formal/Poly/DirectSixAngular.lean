module

public import Poly.DirectSixRank
public import Mathlib.LinearAlgebra.Vandermonde

@[expose] public section

/-! The upper bound of eight for the kernel dimension in §3 of
奇数边形六等分的反射必要性.md. Setting the translation monomials to 1
leaves a circulant matrix. Its vanishing eigenvalues must correspond
to primitive thirtieth roots. -/

noncomputable section
namespace Poly.DirectSix
open Hepta Matrix Finset

namespace Angular
variable {m : ℕ}

def phase (m : ℕ) (b : Fin 6 → ℕ) (j : Fin m) : ℂ :=
  ∑ i, (root m ^ b i) ^ j.val

def V (m : ℕ) := vandermonde (fun j : Fin m => root m ^ j.val)

def incidence (m : ℕ) (b : Fin 6 → ℕ) := indexed m b (fun _ _ => (1 : ℂ))

theorem incidence_le (m : ℕ) (b : Fin 6 → ℕ) (t : Fin 6 → ℂ) :
    (incidence m b).rank ≤ directRank m (root m) b t := by
  let w := (Int.castRingHom ℂ).comp weight
  have he : (directMatrix m (root m) b t).map w = incidence m b := by
    rw [directMatrix,map_indexed]
    simp [w,incidence]
  rw [← he,directRank]
  exact Rank.specialize_rank _ intoFrac (IsFractionRing.injective _ _) w

theorem invertible (hm : 0 < m) : IsUnit (V m).det := by
  apply isUnit_iff_ne_zero.mpr
  rw [V,det_vandermonde_ne_zero_iff]
  exact fun i j he => Fin.ext ((root_primitive hm).pow_inj i.isLt j.isLt he)

theorem diagonalize (hm : 0 < m) (b : Fin 6 → ℕ) :
    incidence m b * V m = V m * diagonal (phase m b) := by
  ext x j
  rw [Matrix.mul_apply,Matrix.mul_diagonal]
  simp only [incidence,indexed,of_apply,V,vandermonde_apply,phase,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun i _ => ?_
  let l : Fin m := ⟨(x.val + b i) % m,Nat.mod_lt _ hm⟩
  rw [sum_eq_single l]
  · rw [ite_eq_left (show (x.val + b i) % m = l.val from rfl),one_mul]
    change (root m ^ ((x.val + b i) % m)) ^ j.val = _
    rw [← reduce_power (root_primitive hm).pow_eq_one,pow_add,mul_pow]
  · intro y _ hy
    rw [ite_eq_right (show (x.val + b i) % m ≠ y.val from fun e => hy (Fin.ext e.symm)),zero_mul]
  · simp

open Classical in
theorem rank_eq (hm : 0 < m) (b : Fin 6 → ℕ) :
    (incidence m b).rank = Fintype.card {j : Fin m // phase m b j ≠ 0} := by
  rw [← rank_mul_eq_left_of_isUnit_det _ _ (invertible hm),diagonalize hm,
    rank_mul_eq_right_of_isUnit_det _ _ (invertible hm),rank_diagonal]

open Classical in
theorem singular_count (hm : 0 < m) (b : Fin 6 → ℕ)
    (hs : ∀ j : ℕ, (∑ i, (root m ^ b i)^j = 0) → orderOf (root m^j) = 30) :
    Fintype.card {j : Fin m // phase m b j = 0} ≤ 8 := by
  let Y := {j : Fin m // phase m b j = 0}
  have he (j : Y) : root m ^ j.val.val ∈ primitiveRoots 30 ℂ := by
    rw [mem_primitiveRoots (by decide : 0 < 30), ← hs _ j.property]
    exact IsPrimitiveRoot.orderOf _
  let f : Y → ↥(primitiveRoots 30 ℂ) := fun j => ⟨_,he j⟩
  have hin : Function.Injective f := by
    intro i j h
    exact Subtype.ext (Fin.ext ((root_primitive hm).pow_inj i.val.isLt j.val.isLt
      (congrArg Subtype.val h)))
  have hc := Fintype.card_le_of_injective f hin
  rw [Fintype.card_coe,(root_primitive (by decide : 0 < 30)).card_primitiveRoots,
    show Nat.totient 30 = 8 by rw [Nat.totient_eq_card_coprime]; decide] at hc
  exact hc

end Angular

theorem angular_lower {m : ℕ} (hm : 0 < m) (_h30 : 30 ∣ m) (b : Fin 6 → ℕ)
    (t : Fin 6 → ℂ)
    (hs : ∀ j : ℕ, (∑ i,(root m^(b i))^j=0) → orderOf (root m^j)=30) :
    m ≤ 8 + directRank m (root m) b t := by
  classical
  have hc := Angular.singular_count hm b hs
  have hr := Angular.incidence_le m b t
  rw [Angular.rank_eq hm,Fintype.card_subtype_compl (fun j => Angular.phase m b j = 0),
    Fintype.card_fin] at hr
  omega

end Poly.DirectSix
