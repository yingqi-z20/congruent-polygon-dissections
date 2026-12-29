module
public import Hepta.PrimeChain
public import Mathlib.LinearAlgebra.Matrix.Rank

@[expose] public section
noncomputable section
namespace Hepta.Lat
open Function Finset Module

variable {L : AddSubgroup ℂ} {I H : Type*} [Fintype I] [Fintype H]
variable (P : Ideal (R L)) [P.IsPrime]

theorem height_family (v : I → L) (hm : ∀ i, mon (v i) - 1 ∈ P) :
    (finrank ℚ (Submodule.span ℚ (Set.range (fun i => (v i).val))):ℕ∞) ≤ P.height := by
  classical
  let u := fun i => (v i).val
  obtain ⟨κ,j,hj,he,hli⟩ := exists_linearIndependent' ℚ u
  let : Fintype κ := Fintype.ofInjective j hj
  let a := (Fintype.equivFin κ).symm
  rw [← he,finrank_span_eq_card hli]
  exact height_rel P (fun i => v (j (a i))) (hli.comp a a.injective) (fun i => hm _)

def edge (x y : L) := mon x - mon y

omit [P.IsPrime] in
theorem diff_mem {x y : L} (h : edge x y ∈ P) : mon (x-y) - 1 ∈ P := by
  have hu := Ideal.mul_mem_right (mon (-y)) P h
  rw [edge,sub_mul,mon_mul,mon_mul,add_neg_cancel,mon_zero] at hu
  rwa [sub_eq_add_neg x y]

theorem two_values {x y o : L}
    (h : edge x o * edge (-y) (-o) - edge y o * edge (-x) (-o) ∈ P)
    (hx : edge x o ∉ P) (hy : edge y o ∉ P) : edge y x ∈ P := by
  have he (v : L) : edge (-v) (-o) * mon v * mon o = - edge v o := by
    unfold edge
    rw [sub_mul,sub_mul,mul_assoc (mon (-o)),mul_comm (mon v) (mon o),
      ← mul_assoc (mon (-o))]
    simp [mon_mul]
  have hf : edge x o * edge y o * edge y x ∈ P := by
    have hu := Ideal.mul_mem_right (mon x * mon y * mon o) P h
    have eq : (edge x o * edge (-y) (-o) - edge y o * edge (-x) (-o)) *
        (mon x * mon y * mon o) = edge x o * edge y o * edge y x := by
      rw [show edge y x = mon y - mon x from rfl]
      linear_combination edge x o * mon x * he y - edge y o * mon y * he x
    rwa [eq] at hu
  exact (Ideal.IsPrime.mem_or_mem ‹P.IsPrime› hf).resolve_left fun hh =>
    (Ideal.IsPrime.mem_or_mem ‹P.IsPrime› hh).elim hx hy

variable (x : H → Fin 6 → L) (o : H → L)

def differences (x : H → Fin 6 → L) (o : H → L) (i : H × Fin 6) : ℂ :=
  (x i.1 i.2).val - (o i.1).val

theorem height_six (hi : LinearIndependent ℚ (differences x o))
    (h : ∀ a i, edge (x a i) (o a) ∈ P) : (↑(6 * Fintype.card H):ℕ∞) ≤ P.height := by
  let v := fun i : H × Fin 6 => x i.1 i.2 - o i.1
  have he := height_family P v fun i => diff_mem P (h i.1 i.2)
  change (finrank ℚ (Submodule.span ℚ (Set.range (differences x o))):ℕ∞) ≤ P.height at he
  rw [finrank_span_eq_card hi,Fintype.card_prod,Fintype.card_fin,Nat.mul_comm] at he
  exact he

theorem height_five (hi : LinearIndependent ℚ (differences x o))
    (h : ∀ a i j,
      edge (x a i) (o a) * edge (-(x a j)) (-(o a)) -
      edge (x a j) (o a) * edge (-(x a i)) (-(o a)) ∈ P) :
    (↑(5 * Fintype.card H):ℕ∞) ≤ P.height := by
  classical
  have hp (a : H) : ∃ j, ∀ i, edge (x a i) (o a) ∈ P ∨ edge (x a i) (x a j) ∈ P := by
    by_cases he : ∀ i, edge (x a i) (o a) ∈ P
    · exact ⟨0,fun i => .inl (he i)⟩
    push Not at he
    obtain ⟨j,hj⟩ := he
    exact ⟨j,fun i => or_iff_not_imp_left.mpr (two_values P (h a j i) hj)⟩
  choose j hj using hp
  let v : H × Fin 6 → L := fun i =>
    x i.1 i.2 - (if edge (x i.1 i.2) (o i.1) ∈ P then o i.1 else x i.1 (j i.1))
  have hv (i : H × Fin 6) : mon (v i) - 1 ∈ P := by
    apply diff_mem
    split
    · assumption
    · next he => exact (hj _ _).resolve_left he
  let W := Submodule.span ℚ (Set.range (fun i => (v i).val))
  let u := fun a => differences x o (a,j a)
  let U := Submodule.span ℚ (Set.range u)
  have hle : Submodule.span ℚ (Set.range (differences x o)) ≤ W ⊔ U := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    have hw : (v i).val ∈ W := Submodule.subset_span (Set.mem_range_self i)
    have hu : u i.1 ∈ U := Submodule.subset_span (Set.mem_range_self i.1)
    by_cases ht : edge (x i.1 i.2) (o i.1) ∈ P
    · exact Submodule.mem_sup_left (show differences x o i ∈ W from by
        simpa [v,ht,differences] using hw)
    refine Submodule.mem_sup.mpr ⟨_,hw,_,hu,?_⟩
    simp [v,ht,u,differences]
  have : FiniteDimensional ℚ W := Module.Finite.span_of_finite ℚ (Set.finite_range _)
  have : FiniteDimensional ℚ U := Module.Finite.span_of_finite ℚ (Set.finite_range _)
  have hw := Submodule.finrank_mono hle
  rw [finrank_span_eq_card hi,Fintype.card_prod,Fintype.card_fin] at hw
  have he := Submodule.finrank_sup_add_finrank_inf_eq W U
  have hu : finrank ℚ U ≤ Fintype.card H := finrank_range_le_card u
  have hh : 5 * Fintype.card H ≤ finrank ℚ W := by omega
  exact (show (↑(5 * Fintype.card H):ℕ∞) ≤ ↑(finrank ℚ W) by exact_mod_cast hh).trans
    (height_family P v hv)

end Hepta.Lat
