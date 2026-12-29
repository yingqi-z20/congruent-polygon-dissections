module
public import Hepta.RankTheorem
public import Mathlib.RingTheory.PowerSeries.Exp

@[expose] public section
noncomputable section
namespace Hepta.Jet
open Matrix Function Module

variable {I J T U : Type} [Fintype I] [Fintype J] [Fintype T]

omit [Fintype I] in
/-- Dimension gained by columns after removing the image of an earlier block. -/
theorem gain (A : Matrix I J ℂ) (B : Matrix I T ℂ)
    (P : (I → ℂ) →ₗ[ℂ] (U → ℂ)) (h : ∀ x, P (A *ᵥ x) = 0) :
    A.rank + (Matrix.of fun u t => P (B.col t) u).rank ≤ (fromCols A B).rank := by
  classical
  let S := LinearMap.range (fromCols A B).mulVecLin
  let Q := P.comp S.subtype
  have hA (x : J → ℂ) : A *ᵥ x ∈ S := by
    refine ⟨Sum.elim x 0,?_⟩
    rw [mulVecLin_apply,fromCols_mulVec]
    change A *ᵥ x + B *ᵥ 0 = _
    rw [mulVec_zero,add_zero]
  have hB (x : T → ℂ) : B *ᵥ x ∈ S := by
    refine ⟨Sum.elim 0 x,?_⟩
    rw [mulVecLin_apply,fromCols_mulVec]
    change A *ᵥ 0 + B *ᵥ x = _
    rw [mulVec_zero,zero_add]
  have ha (x : LinearMap.range A.mulVecLin) : x.val ∈ S := by
    obtain ⟨x,y,hy⟩ := x
    change x ∈ S
    rw [← hy]
    exact hA y
  have hb (x : LinearMap.range A.mulVecLin) : P x.val = 0 := by
    obtain ⟨x,y,hy⟩ := x
    change P x = 0
    rw [← hy]
    exact h y
  let f : LinearMap.range A.mulVecLin →ₗ[ℂ] LinearMap.ker Q :=
    ((LinearMap.range A.mulVecLin).subtype.codRestrict S ha).codRestrict _ hb
  have h₁ := LinearMap.finrank_le_finrank_of_injective
    (show Injective f from fun _ _ h' => Subtype.ext (congrArg (fun z : LinearMap.ker Q =>
      z.val.val) h'))
  let C := Matrix.of fun u t => P (B.col t) u
  have hc : C.mulVecLin = P.comp B.mulVecLin := by
    apply LinearMap.ext
    intro x
    have e {Z : Type} (Y : Matrix Z T ℂ) : Y *ᵥ x = ∑ t, x t • Y.col t := by
      ext1 i
      simp [mulVec,dotProduct,Finset.sum_apply,mul_comm]
    rw [mulVecLin_apply,LinearMap.comp_apply,mulVecLin_apply,e,e,map_sum]
    exact Finset.sum_congr rfl fun t _ => (map_smul P (x t) (B.col t)).symm
  have h₂ : LinearMap.range C.mulVecLin ≤ LinearMap.range Q := by
    rw [hc]
    rintro _ ⟨x,rfl⟩
    exact ⟨⟨_,hB x⟩,rfl⟩
  have h₃ := Submodule.finrank_mono h₂
  have h₄ := Q.finrank_range_add_finrank_ker
  rw [finrank_range_mulVecLin] at h₁ h₃
  change A.rank + C.rank ≤ _
  rw [← finrank_range_mulVecLin (fromCols A B)]
  exact le_trans (Nat.add_le_add h₁ h₃) (le_of_eq ((Nat.add_comm ..).trans h₄))

abbrev Ser := PowerSeries ℂ
abbrev FieldSer := FractionRing Ser
def frac : Ser →+* FieldSer := algebraMap _ _
theorem fi : Injective frac := IsFractionRing.injective Ser _

open PowerSeries in
/-- Replace each column by the first not-necessarily-zero coefficient,
possibly at different orders. This is a lower bound on the generic rank. -/
theorem leading (A : Matrix I J Mass) (φ : Mass →+* Ser)
    (d : T → ℕ) (V : T → J → Ser)
    (hz : ∀ t i k, k < d t → coeff k ((A.map φ *ᵥ V t) i) = 0) :
    (Matrix.of fun i t => coeff (d t) ((A.map φ *ᵥ V t) i)).rank ≤ (A.map intoFrac).rank := by
  classical
  let W : Matrix J T Ser := Matrix.of fun j t => V t j
  let F := A.map φ * W
  have step (i t) : F i t = ((A.map φ *ᵥ V t) i) := rfl
  have div (i t) : PowerSeries.X ^ d t ∣ F i t := by
    rw [X_pow_dvd_iff,step]
    exact hz t i
  choose g hg using div
  let G : Matrix I T Ser := Matrix.of g
  have he : Matrix.of (fun i t => coeff (d t) ((A.map φ *ᵥ V t) i)) = G.map constantCoeff := by
    ext i t
    change coeff (d t) (F i t) = constantCoeff (g i t)
    rw [hg,← coeff_zero_eq_constantCoeff_apply]
    simpa using coeff_X_pow_mul (g i t) (d t) 0
  have hn : frac (PowerSeries.X : Ser) ≠ 0 :=
    fun h => PowerSeries.X_ne_zero (fi (h.trans (map_zero _).symm))
  have ht : G.map frac = F.map frac * diagonal (fun t => ((frac PowerSeries.X)^d t)⁻¹) := by
    ext i t
    rw [mul_diagonal,map_apply,map_apply,hg,map_mul,map_pow]
    change frac (g i t) = _
    field_simp
  rw [he]
  refine (Height.specialize_rank G frac fi constantCoeff).trans ?_
  rw [ht]
  apply le_trans (rank_mul_le_left _ _)
  unfold F
  rw [Matrix.map_mul]
  exact (rank_mul_le_left _ _).trans (Height.specialize_rank A intoFrac intoFrac_inj (frac.comp φ))




open PowerSeries in
/-- Effective order-by-order rank bound for a projected residual matrix. -/
theorem extra (A : Matrix I J Mass) (φ : Mass →+* Ser)
    (d : T → ℕ) (V : T → J → Ser) (P : (I → ℂ) →ₗ[ℂ] (U → ℂ))
    (hP : ∀ x, P (A.map (constantCoeff.comp φ) *ᵥ x) = 0)
    (hz : ∀ t i k, k < d t → coeff k ((A.map φ *ᵥ V t) i) = 0) :
    (A.map (constantCoeff.comp φ)).rank +
    (Matrix.of fun u t => P (fun i => coeff (d t) ((A.map φ *ᵥ V t) i)) u).rank ≤
    (A.map intoFrac).rank := by
  classical
  let B := Matrix.of fun i t => coeff (d t) ((A.map φ *ᵥ V t) i)
  let A₀ := A.map (constantCoeff.comp φ)
  let w : J ⊕ T → ℕ := Sum.elim 0 d
  let W : J ⊕ T → J → Ser := Sum.elim (fun j => Pi.single j 1) V
  apply le_trans (gain A₀ B P hP)
  have h : ∀ t i k, k < w t → coeff k ((A.map φ *ᵥ W t) i) = 0 := by
    rintro (j|t) i k hk
    · exact (Nat.not_lt_zero k hk).elim
    · exact hz t i k hk
  have he : Matrix.of (fun i t => coeff (w t) ((A.map φ *ᵥ W t) i)) =
      fromCols A₀ B := by
    ext i t
    cases t with
    | inl j =>
      simp only [of_apply,w,W,Sum.elim_inl,Pi.zero_apply,mulVec_single_one,coeff_zero_eq_constantCoeff_apply]
      rfl
    | inr t => rfl
  rw [← he]
  exact leading A φ w W h

end Hepta.Jet

