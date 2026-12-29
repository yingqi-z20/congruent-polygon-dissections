module
public import Hepta.JetMode
public import Hepta.FixedFunctional

@[expose] public section
noncomputable section
namespace Hepta.Jet
open Complex Jet
open scoped ComplexConjugate

open Matrix Finset Module
variable {I J : Type} [Fintype I] [Fintype J]

/-- Integer rows capturing a finite family of complex linear conditions on
integer vectors. The reverse implication works even on complex vectors. -/
theorem split_rows (B : Matrix I J ℂ) :
    ∃ (K : Type) (_ : Fintype K) (N : Matrix K J ℤ),
    (∀ x : J → ℤ, B *ᵥ (fun j => (x j:ℂ)) = 0 → N *ᵥ x = 0) ∧
    (∀ x : J → ℂ, N.map (Int.castRingHom ℂ) *ᵥ x = 0 → B *ᵥ x = 0) := by
  classical
  obtain ⟨L,hL,_,h⟩ := Lat.lattice ∅ (Set.range (fun i : I × J => B i.1 i.2))
    Set.finite_empty (Set.finite_range _)
  have hfg : Module.Finite ℤ L := Module.Finite.of_fg (L.fg_toIntSubmodule_iff.mpr hL)
  let e := Module.Free.chooseBasis ℤ L
  let a (i : I) (j : J) : L := ⟨B i j,h (Set.mem_range_self (i,j))⟩
  let N := Matrix.of fun k : I × Module.Free.ChooseBasisIndex ℤ L =>
    fun j => e.coord k.2 (a k.1 j)
  refine ⟨_,inferInstance,N,?_,?_⟩
  · intro x hx
    funext ⟨i,k⟩
    have hz : ∑ j, x j • a i j = 0 := by
      apply Subtype.ext
      simpa [a,zsmul_eq_mul,mul_comm,mulVec,dotProduct]
        using congrFun hx i
    have ht := congrArg (e.coord k) hz
    simpa [mulVec,dotProduct,N,mul_comm] using ht
  · intro x hx
    have he (i j) : B i j = ∑ k, (N (i,k) j:ℂ)*(e k:ℂ) := by
      have ht := congrArg L.subtype (e.sum_repr (a i j))
      rw [map_sum] at ht
      simp only [map_zsmul,zsmul_eq_mul] at ht
      exact ht.symm
    funext i
    simp only [mulVec,dotProduct,he,sum_mul,Pi.zero_apply]
    rw [sum_comm]
    apply sum_eq_zero
    intro k _
    have ht := congrFun hx (i,k)
    simp only [mulVec,dotProduct,Matrix.map_apply,Int.coe_castRingHom,Pi.zero_apply] at ht
    simp_rw [mul_right_comm _ (e k:ℂ)]
    rw [← sum_mul,ht,zero_mul]

end Hepta.Jet

