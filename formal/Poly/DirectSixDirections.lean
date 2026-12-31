/- The cyclotomic field tower and the grouping proof adapt
   ../../heptagon5/formal/Hepta/Directions.lean.
   See ../../heptagon5/formal/NOTICE and ../../heptagon5/formal/LICENSE. -/
module

public import Hepta.Directions
public import Mathlib.LinearAlgebra.Dimension.OrzechProperty

@[expose] public section

/-! Independent vertex differences in simultaneous rotations.
The triangular change from consecutive edges to offsets from 1 works
for any order n > 1, including composite n. -/

noncomputable section
namespace Poly.DirectSix
open Hepta Finset Module Polynomial

def blocks (n m : ℕ) := (n.lcm m).totient / n.totient

variable {n m : ℕ}

theorem independent_blocks (hn : 0 < n) (hm : 0 < m) :
    LinearIndependent (Cyc n) (fun i : Fin (blocks n m) => root m ^ i.val) := by
  let K := Cyc n
  let E := Algebra.adjoin K ({root m}:Set ℂ)
  have : IsCyclotomicExtension {n} ℚ K := cyc_ext hn
  have := IsCyclotomicExtension.finiteDimensional {n} ℚ K
  have hr := root_primitive hm
  have hi : IsIntegral K (root m) := (hr.isIntegral hm).tower_top
  let b := Algebra.adjoin.powerBasis hi
  have : FiniteDimensional K E := b.finite
  have : FiniteDimensional ℚ E := Module.Finite.trans K E
  let x : E := ⟨root m,Algebra.self_mem_adjoin_singleton _ _⟩
  let y : K := ⟨root n,IntermediateField.mem_adjoin_simple_self ℚ _⟩
  have hx : IsPrimitiveRoot x m := IsPrimitiveRoot.coe_submonoidClass_iff.mp hr
  have hy : IsPrimitiveRoot y n := IsPrimitiveRoot.coe_submonoidClass_iff.mp (root_primitive hn)
  have hu := (hy.map_of_injective (algebraMap K E).injective).lcm_totient_le_finrank hx
    (cyclotomic.irreducible_rat (Nat.lcm_pos hn hm))
  rw [← finrank_mul_finrank ℚ K E, show finrank ℚ K = n.totient from cyc_rank hn,
    b.finrank,Algebra.adjoin.powerBasis_dim] at hu
  exact li_powers (Nat.div_le_of_le_mul hu)

def offset (n : ℕ) (i : Fin n.totient) := root n ^ (i.val+1) - 1

private theorem independent_offsets (hn : 1 < n) : LinearIndependent ℚ (offset n) := by
  have hn' : 0 < n := by omega
  let : NeZero n := ⟨hn'.ne'⟩
  have hr := root_primitive hn'
  have hd : (minpoly ℚ (root n)).natDegree = n.totient := by
    rw [← hr.minpoly_eq_cyclotomic_of_irreducible (cyclotomic.irreducible_rat hn'),
      natDegree_cyclotomic]
  let v := fun i : Fin n.totient => root n ^ i.val * (root n - 1)
  have hv : LinearIndependent ℚ v := by
    apply Fintype.linearIndependent_iff.mpr
    intro g hg
    apply Fintype.linearIndependent_iff.mp (li_powers hd.ge) g
    apply mul_right_cancel₀ (sub_ne_zero.mpr (hr.ne_one hn))
    rw [sum_mul,zero_mul]
    simpa only [v,smul_mul_assoc] using hg
  let W := Submodule.span ℚ (Set.range (offset n))
  have hw : Submodule.span ℚ (Set.range v) ≤ W := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    have h (j) : offset n j ∈ W := Submodule.subset_span (Set.mem_range_self j)
    have h' : root n ^ i.val - 1 ∈ W := by
      rcases i with ⟨_|k,hk⟩
      · simp
      exact h ⟨k,by omega⟩
    have he := W.sub_mem (h i) h'
    simp only [offset,pow_succ,sub_sub_sub_cancel_right] at he
    change v i ∈ W
    simpa only [v,mul_sub,mul_one] using he
  have : FiniteDimensional ℚ W := Module.Finite.span_of_finite ℚ (Set.finite_range _)
  rw [linearIndependent_iff_card_le_finrank_span]
  exact (finrank_span_eq_card hv).symm.le.trans (Submodule.finrank_mono hw)

private theorem offset_mem (i) : offset n i ∈ Cyc n :=
  sub_mem (pow_mem (IntermediateField.mem_adjoin_simple_self ℚ (root n)) _) (one_mem _)

theorem block_basis (hn : 1 < n) (hm : 0 < m) :
    LinearIndependent ℚ (fun i : Fin (blocks n m) × Fin n.totient =>
      root m ^ i.1.val * root n ^ (i.2.val+1) - root m ^ i.1.val) := by
  let v := fun i : Fin n.totient => (⟨offset n i,offset_mem i⟩ : Cyc n)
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
    change g (l,j) • (offset n j * root m ^ l.val) = _
    rw [offset,mul_comm, mul_sub,mul_one]
  have hb := Fintype.linearIndependent_iff.mp (independent_blocks (by omega) hm) a ha i.1
  have hc : ∑ j, g (i.1,j) • offset n j = 0 := by
    have hh := congrArg (fun u : Cyc n => (u:ℂ)) hb
    simpa [a,v] using hh
  exact Fintype.linearIndependent_iff.mp (independent_offsets hn) _ hc i.2

end Poly.DirectSix
