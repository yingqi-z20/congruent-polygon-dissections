module
public import Hepta.Cyclotomic

@[expose] public section
noncomputable section
namespace Hepta
open Finset Module Polynomial

def groups (m : ℕ) := m.totient / 6

variable {m : ℕ}

theorem li_powers {K : Type*} [Field K] [Algebra K ℂ] {x : ℂ} {n : ℕ}
    (h : n ≤ (minpoly K x).natDegree) :
    LinearIndependent K (fun i : Fin n => x ^ i.val) :=
  (linearIndependent_pow (K := K) x).comp (Fin.castLE h) (Fin.castLE_injective h)

theorem independent_groups (hm : 0 < m) :
    LinearIndependent (Cyc 7) (fun i : Fin (groups m) => root m ^ i.val) := by
  let K := Cyc 7
  let E := Algebra.adjoin K ({root m}:Set ℂ)
  have : IsCyclotomicExtension {7} ℚ K := cyc_ext (by decide)
  have := IsCyclotomicExtension.finiteDimensional {7} ℚ K
  have hr := root_primitive hm
  have hi : IsIntegral K (root m) := (hr.isIntegral hm).tower_top
  let b := Algebra.adjoin.powerBasis hi
  have : FiniteDimensional K E := b.finite
  have : FiniteDimensional ℚ E := Module.Finite.trans K E
  let x : E := ⟨root m,Algebra.self_mem_adjoin_singleton _ _⟩
  have hx : IsPrimitiveRoot x m := IsPrimitiveRoot.coe_submonoidClass_iff.mp hr
  have hu := hx.lcm_totient_le_finrank hx (cyclotomic.irreducible_rat (Nat.lcm_pos hm hm))
  rw [Nat.lcm_self,← finrank_mul_finrank ℚ K E,
    show finrank ℚ K = 6 from (cyc_rank (by decide : 0 < 7)).trans (by decide),
    b.finrank,Algebra.adjoin.powerBasis_dim] at hu
  exact li_powers (Nat.div_le_of_le_mul hu)

def offset7 (i : Fin 6) := root 7 ^ (i.val+1) - 1

theorem independent_offsets : LinearIndependent ℚ offset7 := by
  have h₇ := root_primitive (by decide : 0 < 7)
  have hd : (minpoly ℚ (root 7)).natDegree = 6 := by
    rw [← h₇.minpoly_eq_cyclotomic_of_irreducible (cyclotomic.irreducible_rat (by decide)),
      natDegree_cyclotomic]
    decide
  let v := fun i : Fin 6 => root 7 ^ i.val
  have hi : LinearIndependent ℚ v := li_powers hd.ge
  have hu : ∑ i : Fin 6, v i * root 7 = -1 := by
    have he := h₇.geom_sum_eq_zero (by decide)
    rw [← Fin.sum_univ_eq_sum_range,Fin.sum_univ_succ] at he
    simp only [Fin.val_zero,pow_zero,Fin.val_succ,pow_succ] at he
    exact eq_neg_of_add_eq_zero_right he
  apply Fintype.linearIndependent_iff.mpr
  intro g hg
  let s := ∑ i, g i
  have he : ∑ i, (g i + s) • v i = 0 := by
    apply mul_right_cancel₀ (h₇.ne_zero (by decide))
    rw [sum_mul,zero_mul]
    simp only [offset7,smul_sub,pow_succ,Finset.sum_sub_distrib,← sum_smul] at hg
    simp only [add_smul,add_mul,smul_mul_assoc,Finset.sum_add_distrib,← smul_sum,hu,smul_neg]
    rw [← sub_eq_add_neg]
    exact hg
  have h := Fintype.linearIndependent_iff.mp hi _ he
  have ht := Finset.sum_congr (rfl : (univ : Finset (Fin 6)) = univ) (fun i _ => h i)
  rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,sum_const_zero] at ht
  change s + 6 • s = 0 at ht
  norm_num [nsmul_eq_mul] at ht
  intro i
  linarith [h i]

theorem offset_mem (i) : offset7 i ∈ Cyc 7 :=
  sub_mem (pow_mem (IntermediateField.mem_adjoin_simple_self ℚ (root 7)) _) (one_mem _)

theorem direction_basis (hm : 0 < m) :
    LinearIndependent ℚ (fun i : Fin (groups m) × Fin 6 =>
      root m ^ i.1.val * root 7 ^ (i.2.val+1) - root m ^ i.1.val) := by
  let v := fun i : Fin 6 => (⟨offset7 i,offset_mem i⟩ : Cyc 7)
  apply Fintype.linearIndependent_iff.mpr
  intro g hg i
  let a := fun l => ∑ j, g (l,j) • v j
  have ha : ∑ l, a l • (root m ^ l.val) = 0 := by
    rw [Fintype.sum_prod_type] at hg
    refine Eq.trans (sum_congr rfl ?_) hg
    intro l _
    unfold a
    rw [sum_smul]
    apply sum_congr rfl
    intro j _
    rw [smul_assoc]
    change g (l,j) • (offset7 j * root m ^ l.val) = _
    rw [offset7,mul_comm, mul_sub,mul_one]
  have hb := Fintype.linearIndependent_iff.mp (independent_groups hm) a ha i.1
  have hc : ∑ j, g (i.1,j) • offset7 j = 0 := by
    have hh := congrArg (fun u : Cyc 7 => (u:ℂ)) hb
    simpa [a,v] using hh
  exact Fintype.linearIndependent_iff.mp independent_offsets _ hc i.2

end Hepta
