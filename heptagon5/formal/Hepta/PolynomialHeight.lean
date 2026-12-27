module
public import Hepta.Height
public import Mathlib.RingTheory.MvPolynomial.Basic
public import Mathlib.RingTheory.FiniteType
public import Mathlib.LinearAlgebra.Matrix.Rank

@[expose] public section
noncomputable section
namespace Hepta.Height
open MvPolynomial Function Finset Module

variable {R S K : Type*} [CommRing R] [CommRing S] [Field K] {r : ℕ}

/-- Zero out the first n coordinates. These endomorphisms supply a
prime chain even after restriction to a subring containing each Xᵢ. -/
def kill (n : ℕ) : MvPolynomial (Fin r) K →+* MvPolynomial (Fin r) K :=
  eval₂Hom C (fun i => if i.val < n then 0 else X i)

theorem kill_succ (n : ℕ) (x : MvPolynomial (Fin r) K) :
    kill (n+1) (kill n x) = kill (n+1) x := by
  have he : (kill (n+1)).comp (kill n) =
      (kill (n+1) : MvPolynomial (Fin r) K →+* _) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [kill]
    intro i
    by_cases h : i.val < n
    · simp [kill,h,h.le]
    · simp [kill,h]
  exact DFunLike.congr_fun he x

theorem kill_last (x : MvPolynomial (Fin r) K) : kill r x = C (eval 0 x) := by
  have he : (kill r : MvPolynomial (Fin r) K →+* _) = C.comp (eval 0) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [kill]
    intro i
    simp [kill]
  exact DFunLike.congr_fun he x

theorem variable_height (ε : S →+* R) (f : R →+* K) (hf : Injective f)
    (g : S →+* MvPolynomial (Fin r) K) (he : ∀ x, eval 0 (g x) = f (ε x))
    (hg : ∀ i, ∃ x, g x = X i) : (r:ℕ∞) ≤ (RingHom.ker ε).height := by
  let P := fun n => RingHom.ker ((kill n).comp g)
  have hi (i : ℕ) : (P i).IsPrime := RingHom.ker_isPrime _
  have hlt (n) (h : n < r) : P n < P (n+1) := by
    apply lt_of_le_not_ge
    · intro x hx
      change kill n (g x) = 0 at hx
      change kill (n+1) (g x) = 0
      rw [← kill_succ n,hx,map_zero]
    intro hle
    let i : Fin r := ⟨n,h⟩
    obtain ⟨x,hx⟩ := hg i
    have h₁ : x ∈ P (n+1) := by
      change kill (n+1) (g x) = 0
      rw [hx,kill,eval₂Hom_X',ite_eq_left (Nat.lt_succ_self n)]
    have h₂ : kill n (g x) = 0 := hle h₁
    rw [hx,kill,eval₂Hom_X',ite_eq_right (lt_irrefl n)] at h₂
    exact X_ne_zero i h₂
  refine (chain P hi hlt).trans (Ideal.height_mono ?_)
  intro x hx
  change kill r (g x) = 0 at hx
  rw [kill_last,he] at hx
  exact hf (C_injective (Fin r) K (by rw [map_zero,map_zero]; exact hx))

variable {I J : Type*} [Fintype J]

/-- Coefficients of coordinates dual to a basis of the columns. -/
theorem duals (A : Matrix I J K) :
    ∃ (e : Fin A.rank → J) (θ : (I → K) →ₗ[K] (Fin A.rank → K)),
      ∀ i, θ (A.col (e i)) = Pi.single i 1 := by
  classical
  obtain ⟨κ,j,hj,he,hli⟩ := exists_linearIndependent' K A.col
  let : Fintype κ := Fintype.ofInjective j hj
  have hc : Fintype.card κ = A.rank := by
    rw [← A.finrank_span_range_col,← he,finrank_span_eq_card hli]
  let v := (Fintype.equivFinOfCardEq hc).symm
  let e := j ∘ v
  have hu : LinearIndependent K (A.col ∘ e) := hli.comp v v.injective
  let b := Basis.span hu
  let u := b.constr K (fun i => Pi.single i (1:K))
  obtain ⟨θ,hθ⟩ := LinearMap.exists_extend u
  refine ⟨e,θ,fun i => ?_⟩
  have hv := LinearMap.congr_fun hθ (b i)
  have hx : u (b i) = Pi.single i (1:K) := Basis.constr_basis ..
  rw [hx] at hv
  simp [b] at hv
  exact hv

end Hepta.Height
