module
public import Hepta.Regular
public import Mathlib.NumberTheory.Cyclotomic.PrimitiveRoots

@[expose] public section
noncomputable section
namespace Hepta
open Function Module IntermediateField Polynomial

/-- A concrete copy of the m-th cyclotomic field inside the plane. -/
abbrev Cyc (m : ℕ) : IntermediateField ℚ ℂ := ℚ⟮root m⟯

variable {m : ℕ}

theorem mem_cyc (hm : 0 < m) {x : ℂ} (h : x^m = 1) : x ∈ Cyc m := by
  let : NeZero m := ⟨hm.ne'⟩
  obtain ⟨j,_,rfl⟩ := (root_primitive hm).eq_pow_of_pow_eq_one h
  exact pow_mem (IntermediateField.mem_adjoin_simple_self ℚ (root m)) _

theorem cyc_ext (hm : 0 < m) : IsCyclotomicExtension {m} ℚ (Cyc m) := by
  let : NeZero m := ⟨hm.ne'⟩
  have hi : IsIntegral ℚ (root m) := ((root_primitive hm).isIntegral hm).tower_top
  refine IsCyclotomicExtension.equiv _ _ _ (h := ?_) (.refl : (Cyc m).toSubalgebra ≃ₐ[ℚ] _)
  unfold Cyc
  rw [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hi.isAlgebraic]
  exact (root_primitive hm).adjoin_isCyclotomicExtension ℚ

theorem cyc_rank (hm : 0 < m) : finrank ℚ (Cyc m) = m.totient := by
  let : NeZero m := ⟨hm.ne'⟩
  have := cyc_ext hm
  exact IsCyclotomicExtension.finrank _ (cyclotomic.irreducible_rat hm)

/-- In particular no five-dimensional K-subspace can contain the seven vertices. -/
theorem six_rank (hm : 0 < m) (h7 : ¬7 ∣ m) :
    6 ≤ finrank (Cyc m) (Algebra.adjoin (Cyc m) ({root 7} : Set ℂ)) := by
  let K := Cyc m
  let E := Algebra.adjoin K ({root 7} : Set ℂ)
  have hK : IsCyclotomicExtension {m} ℚ K := cyc_ext hm
  have hfinK := IsCyclotomicExtension.finiteDimensional {m} ℚ K
  have hr := root_primitive (by decide : 0 < 7)
  have hi : IsIntegral K (root 7) := (hr.isIntegral (by decide)).tower_top
  have hfinE : FiniteDimensional K E := (Algebra.adjoin.powerBasis hi).finite
  have : FiniteDimensional ℚ E := Module.Finite.trans K E
  let r : E := ⟨root 7,Algebra.self_mem_adjoin_singleton K (root 7)⟩
  let a : K := ⟨root m, IntermediateField.mem_adjoin_simple_self ℚ (root m)⟩
  have ha : IsPrimitiveRoot a m := IsPrimitiveRoot.coe_submonoidClass_iff.mp (root_primitive hm)
  have hb : IsPrimitiveRoot r 7 := IsPrimitiveRoot.coe_submonoidClass_iff.mp hr
  have he := (ha.map_of_injective (algebraMap K E).injective).lcm_totient_le_finrank
    hb (cyclotomic.irreducible_rat (Nat.lcm_pos hm (by decide)))
  have hc := ((Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 7)).mpr h7).symm
  rw [hc.lcm_eq_mul,Nat.totient_mul hc,Nat.totient_prime (by decide : Nat.Prime 7),
    ← finrank_mul_finrank ℚ K E, show finrank ℚ K = m.totient from cyc_rank hm] at he
  exact Nat.le_of_mul_le_mul_left he (Nat.totient_pos.mpr hm)

theorem six_subspace (hm : 0 < m) (h7 : ¬7 ∣ m) (V : Submodule (Cyc m) ℂ)
    [FiniteDimensional (Cyc m) V] (h : ∀ j : ℕ, root 7 ^ j ∈ V) : 6 ≤ finrank (Cyc m) V := by
  apply le_trans (six_rank hm h7)
  rw [← Subalgebra.finrank_toSubmodule]
  apply Submodule.finrank_mono
  rw [Algebra.adjoin_eq_span, Submodule.span_le]
  have he : Submonoid.closure ({root 7} : Set ℂ) ≤ Submonoid.powers (root 7) := by
    apply Submonoid.closure_le.mpr
    exact Set.singleton_subset_iff.mpr (Submonoid.mem_powers _)
  intro x hx
  obtain ⟨j,rfl⟩ := (Submonoid.mem_powers_iff ..).mp (he hx)
  exact h j

end Hepta
