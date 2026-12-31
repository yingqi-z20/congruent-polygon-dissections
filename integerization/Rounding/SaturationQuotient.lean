module

public import Rounding.Basic
public import Mathlib.LinearAlgebra.Dimension.Torsion.Basic
public import Mathlib.LinearAlgebra.Dimension.RankNullity
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.GroupTheory.FiniteAbelian.Basic

/-! Quotienting out a subgroup can create torsion even in a free
abelian group. Keep those finite cosets in the fibers of a projection
to the free quotient. -/

@[expose] public section
noncomputable section
namespace Rounding
open Module
variable {M : Type} [AddCommGroup M] {d : ℕ}

/-- The period quotient has additive lifts of the coordinate basis. The
section splits the saturated kernel, even for nonprimitive periods. -/
theorem grid_section (P : M →+ Grid d) (hP : Function.Surjective P) :
    ∃ β : Grid d →+ M, ∀ z, P (β z) = z := by
  obtain ⟨β,hβ⟩ := Module.projective_lifting_property P.toIntLinearMap LinearMap.id hP
  exact ⟨β.toAddMonoidHom, fun z => DFunLike.congr_fun hβ z⟩

variable [Module.Finite ℤ M]

/-- Coordinates on the free part of a finitely generated abelian group.
The kernel is exactly the torsion subgroup, which is finite. -/
theorem exists_grid_free_part (h : finrank ℤ M = d) :
    ∃ P : M →+ Grid d, Function.Surjective P ∧
      (∀ x : M, P x = 0 ↔ IsOfFinAddOrder x) ∧ (P.ker : Set M).Finite := by
  let T := Submodule.torsion ℤ M
  have hT : finrank ℤ (M ⧸ T) = d :=
    (finrank_quotient_eq_of_le_torsion (show T ≤ Submodule.torsion ℤ M from le_rfl)).trans h
  let e := (finBasisOfFinrankEq ℤ (M ⧸ T) hT).equivFun
  let P := (e.toLinearMap.comp T.mkQ).toAddMonoidHom
  have hk (x : M) : P x = 0 ↔ x ∈ T := by
    change e (T.mkQ x) = 0 ↔ x ∈ T
    rw [map_eq_zero_iff e e.injective, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  refine ⟨P,e.surjective.comp T.mkQ_surjective,?_,?_⟩
  · intro x
    rw [hk, ← T.mem_toAddSubgroup]
    unfold T
    rw [Submodule.torsion_int]
    rfl
  · let _ : Finite T := Module.finite_of_fg_torsion T Submodule.torsion_isTorsion
    exact (Set.toFinite (T : Set M)).subset (fun x hx => (hk x).mp hx)

/-- Project onto the lattice of rank d. The first kernel description is
saturation and the second asserts finite index of N in that kernel. -/
theorem exists_grid_projection (N : Submodule ℤ M) (h : finrank ℤ M = d + finrank ℤ N) :
    ∃ P : M →+ Grid d, Function.Surjective P ∧
      (∀ x : M, P x = 0 ↔ ∃ n : ℕ, 0 < n ∧ n • x ∈ N) ∧
      (N.mkQ '' (P.ker : Set M)).Finite := by
  have hd : finrank ℤ (M ⧸ N) = d :=
    Nat.add_right_cancel (N.finrank_quotient_add_finrank.trans h)
  obtain ⟨f,hf,hk,ht⟩ := exists_grid_free_part hd
  refine ⟨f.comp N.mkQ.toAddMonoidHom,hf.comp N.mkQ_surjective,?_,?_⟩
  · intro x
    change f (N.mkQ x) = 0 ↔ _
    rw [hk,isOfFinAddOrder_iff_nsmul_eq_zero]
    apply exists_congr
    intro n
    rw [← map_nsmul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  · apply ht.subset
    rintro _ ⟨x,hx,rfl⟩
    exact hx

end Rounding
