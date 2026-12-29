module
public import Hepta.Mass
public import Hepta.Height
public import Mathlib.LinearAlgebra.Basis.VectorSpace

@[expose] public section
noncomputable section
namespace Hepta.Height
open Function Finset Module

/-! Cutting one coordinate at a time in the rational span of finitely
many difference vectors. -/
variable {n : ℕ} {v : Fin n → ℂ}

theorem coord (h : LinearIndependent ℚ v) :
    ∃ w : ℂ →ₗ[ℚ] (Fin n → ℚ), ∀ i, w (v i) = Pi.single i 1 := by
  let b := Basis.span h
  let u := b.constr ℚ (fun i => Pi.single i (1:ℚ))
  obtain ⟨w,hw⟩ := LinearMap.exists_extend u
  refine ⟨w,fun i => ?_⟩
  have e := LinearMap.congr_fun hw (b i)
  have he : u (b i) = Pi.single i (1:ℚ) := Basis.constr_basis ..
  rw [he] at e
  simpa [b] using e

def cut (v : Fin n → ℂ) (w : ℂ →ₗ[ℚ] (Fin n → ℚ)) (k : ℕ) : ℂ →ₗ[ℚ] ℂ where
  toFun z := ∑ i : Fin n, if k ≤ i.val then w z i • v i else 0
  map_add' x y := by simp [add_smul,ite_add_zero,sum_add_distrib]
  map_smul' c x := by simp [smul_sum,smul_ite,mul_smul]

theorem flag (h : LinearIndependent ℚ v) :
    ∃ p : ℕ → ℂ →+ ℂ, (∀ i : Fin n, p i.val (v i) = v i) ∧
      (∀ i : Fin n, p (i.val+1) (v i) = 0) ∧
      (∀ k x, p (k+1) (p k x) = p (k+1) x) := by
  obtain ⟨w,hw⟩ := coord h
  have hv (k : ℕ) (i) : cut v w k (v i) = if k ≤ i.val then v i else 0 := by
    change (∑ j : Fin n, if k ≤ j.val then w (v i) j • v j else 0) = _
    rw [sum_eq_single i]
    · simp [hw]
    · intro b _ hne
      simp [hw,Pi.single_eq_of_ne hne]
    · simp
  refine ⟨fun k => (cut v w k).toAddMonoidHom,
    fun i => (hv ..).trans (ite_eq_left le_rfl),
    fun i => (hv ..).trans (ite_eq_right (by omega)),fun k x => ?_⟩
  change cut v w (k+1) (∑ i : Fin n, if k ≤ i.val then w x i • v i else 0) =
    ∑ i : Fin n, if k+1 ≤ i.val then w x i • v i else 0
  rw [map_sum]
  apply sum_congr rfl
  intro i _
  by_cases hk : k ≤ i.val
  · rw [ite_eq_left hk,map_smul,hv,smul_ite,smul_zero]
  · rw [ite_eq_right hk,map_zero,ite_eq_right (by omega)]

end Hepta.Height
