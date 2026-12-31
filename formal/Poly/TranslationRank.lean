module

public import Hepta.Directions
public import Mathlib.Data.Nat.Factorization.Basic

@[expose] public section

/-! The rational rank of a choice of one endpoint difference or endpoint
sum per side. In the quotient by their span every vertex is ± the first
one. An odd subpolygon then kills the remaining one-dimensional space. -/

noncomputable section
namespace Poly.Translation
open Hepta Module Polynomial Finset

variable {n : ℕ}

open Classical in
/-- The lower bound on the number of translation classes. -/
def bound (n : ℕ) : ℕ :=
  if ∃ a : ℕ, n = 2 ^ a then n.totient - 1 else n.totient

theorem bound_of_two_pow (a : ℕ) : bound (2^a) = (2^a : ℕ).totient - 1 := by
  rw [bound, ite_eq_left ⟨a, rfl⟩]

theorem bound_of_not_two_pow (h : ¬ ∃ a : ℕ, n = 2 ^ a) : bound n = n.totient := by
  rw [bound, ite_eq_right h]

theorem bound_of_odd (hn : 1 < n) (ho : Odd n) : bound n = n.totient := by
  apply bound_of_not_two_pow
  rintro ⟨_|m,rfl⟩
  · simp at hn
  · rw [pow_succ] at ho
    have := Nat.odd_iff.mp ho
    omega

theorem bound_five : bound 5 = 4 := by
  rw [bound_of_odd (by decide) (by decide)]
  decide

theorem two_le_bound (hn : 3 ≤ n) (h : n ≠ 4) : 2 ≤ bound n := by
  by_cases hpow : ∃ a : ℕ, n = 2 ^ a
  · obtain ⟨_|a,rfl⟩ := hpow
    · simp at hn
    have ha : 2 ≤ a := by
      by_contra! hl
      interval_cases a
      · norm_num at hn
      · norm_num at h
    rw [bound_of_two_pow, Nat.totient_prime_pow_succ Nat.prime_two]
    have := Nat.pow_le_pow_right (by decide : 0 < 2) ha
    omega
  rw [bound_of_not_two_pow hpow]
  by_contra! he
  have := Nat.dvd_two_of_totient_le_one (by omega : 0 < n) (show n.totient ≤ 1 by omega)
  exact (Nat.le_of_dvd (by decide : 0 < 2) this).not_gt hn

private theorem signed_sum (W : Submodule ℚ ℂ) (f : ℕ → ℂ) (k : ℕ)
    (hf : ∀ i < k, f i - 1 ∈ W ∨ f i + 1 ∈ W) :
    ∃ z : ℤ, z % 2 = (k : ℤ) % 2 ∧ (∑ i ∈ range k, f i) - (z : ℂ) ∈ W := by
  induction k with
  | zero => exact ⟨0, rfl, by simp⟩
  | succ k ih =>
    obtain ⟨z,hz,hw⟩ := ih (fun i hi => hf i (by omega))
    rw [sum_range_succ]
    rcases hf k k.lt_succ_self with hm | hm
    · refine ⟨z+1,by omega,?_⟩
      push_cast
      convert W.add_mem hw hm using 1
      abel
    · refine ⟨z-1,by omega,?_⟩
      push_cast
      convert W.add_mem hw hm using 1
      abel

private theorem odd_part (hn : 0 < n) (h : ¬ ∃ a : ℕ, n = 2 ^ a) (W : Submodule ℚ ℂ)
    (hv : ∀ j < n, root n ^ j - 1 ∈ W ∨ root n ^ j + 1 ∈ W) : (1 : ℂ) ∈ W := by
  obtain ⟨a,m,ho,he⟩ := Nat.exists_eq_two_pow_mul_odd hn.ne'
  have hm : 1 < m := by
    have := ho.pos
    by_contra! hu
    exact h ⟨a,by simpa [show m = 1 by omega] using he⟩
  have hs := ((root_primitive hn).pow hn he).geom_sum_eq_zero hm
  obtain ⟨z,hz,hw⟩ := signed_sum W (fun i => (root n ^ (2^a))^i) m (fun i hi => by
    rw [← pow_mul]
    exact hv _ ((Nat.mul_lt_mul_of_pos_left hi (by positivity : 0 < 2^a)).trans_eq he.symm))
  rw [hs,zero_sub, W.neg_mem_iff] at hw
  have hne : z ≠ 0 := by have := Nat.odd_iff.mp ho; omega
  have hne' : (z : ℂ) ≠ 0 := by exact_mod_cast hne
  simpa [Rat.smul_def, hne'] using W.smul_mem ((z:ℚ)⁻¹) hw

private theorem vertices_rank (hn : 0 < n) (W : Submodule ℚ ℂ) [FiniteDimensional ℚ W]
    (hv : ∀ j < n, root n ^ j ∈ W) : n.totient ≤ finrank ℚ W := by
  let : NeZero n := ⟨hn.ne'⟩
  have hd : (minpoly ℚ (root n)).natDegree = n.totient := by
    rw [← (root_primitive hn).minpoly_eq_cyclotomic_of_irreducible
      (cyclotomic.irreducible_rat hn),natDegree_cyclotomic]
  have hi : LinearIndependent ℚ (fun i : Fin n.totient => root n ^ i.val) :=
    li_powers hd.ge
  have hle : Submodule.span ℚ (Set.range (fun i : Fin n.totient => root n ^ i.val)) ≤ W := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact hv _ (i.isLt.trans_le (Nat.totient_le _))
  simpa only [finrank_span_eq_card hi,Fintype.card_fin] using Submodule.finrank_mono hle

theorem signed_rank (hn : 0 < n) (W : Submodule ℚ ℂ) [FiniteDimensional ℚ W]
    (hs : ∀ j < n, root n ^ (j+1) - root n ^ j ∈ W ∨
                    root n ^ (j+1) + root n ^ j ∈ W) :
    bound n ≤ finrank ℚ W := by
  have hv (j : ℕ) (hj : j < n) : root n ^ j - 1 ∈ W ∨ root n ^ j + 1 ∈ W := by
    induction j with
    | zero => exact Or.inl (by simp)
    | succ j ih =>
      have hl : j < n := by omega
      rcases hs j hl with h|h <;> rcases ih hl with g|g
      · left; simpa only [sub_add_sub_cancel] using W.add_mem h g
      · right; convert W.add_mem h g using 1; abel
      · right; convert W.sub_mem h g using 1; abel
      · left; convert W.sub_mem h g using 1; abel
  have hle (V : Submodule ℚ ℂ) [FiniteDimensional ℚ V] (hle : W ≤ V) (hu : (1:ℂ) ∈ V) :
      n.totient ≤ finrank ℚ V := by
    apply vertices_rank hn
    intro j hj
    rcases hv j hj with h|h
    · simpa using V.add_mem (hle h) hu
    · simpa using V.sub_mem (hle h) hu
  by_cases hp : ∃ a : ℕ, n = 2 ^ a
  · rw [bound, ite_eq_left hp]
    let U := Submodule.span ℚ ({1} : Set ℂ)
    have h := hle (W ⊔ U) le_sup_left (Submodule.mem_sup_right
      (Submodule.mem_span_singleton_self (1:ℂ)))
    have he := Submodule.finrank_sup_add_finrank_inf_eq W U
    have hu : finrank ℚ U = 1 := finrank_span_singleton one_ne_zero
    omega
  rw [bound_of_not_two_pow hp]
  exact hle W le_rfl (odd_part hn hp W hv)

end Poly.Translation
