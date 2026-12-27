module
public import Hepta.PolynomialHeight

@[expose] public section
noncomputable section
namespace Hepta.Height
open Function MvPolynomial Finset Module

variable {R K I J : Type*} [CommRing R] [Field K] [Fintype I] [Fintype J] {r : ℕ}

def form : (I → R) →ₗ[R] MvPolynomial I R where
  toFun v := ∑ i, C (v i) * X i
  map_add' x y := by simp [add_mul,Finset.sum_add_distrib]
  map_smul' c v := by simp [MvPolynomial.smul_eq_C_mul,Finset.mul_sum,mul_assoc]

theorem eval_zero (x : I → R) : eval 0 (form x) = 0 := by simp [form]

theorem form_single [DecidableEq I] (i : I) :
    form (Pi.single i (1:R)) = X i := by
  simp [form,Pi.single_apply]

section
variable [DecidableEq I]

def shift (f : R →+* K) (θ : (I → K) →ₗ[K] (Fin r → K)) :
    MvPolynomial I R →+* MvPolynomial (Fin r) K :=
  eval₂Hom (C.comp f) (fun i => form (θ (Pi.single i 1)))

theorem shift_form (f : R →+* K) (θ : (I → K) →ₗ[K] (Fin r → K)) (v : I → R) :
    shift f θ (form v) = form (θ (f ∘ v)) := by
  have he : (f ∘ v) = ∑ i, f (v i) • (Pi.single i 1 : I → K) := by
    ext i
    simp [Finset.sum_apply, Pi.single_apply]
  rw [he,map_sum,map_sum]
  change shift f θ (∑ i, C (v i) * X i) = _
  rw [map_sum]
  apply sum_congr rfl
  intro i _
  rw [map_mul,shift,eval₂Hom_C,eval₂Hom_X',RingHom.comp_apply,map_smul,map_smul,
    MvPolynomial.smul_eq_C_mul]

omit [Fintype I] in
theorem eval_shift (f : R →+* K) (θ : (I → K) →ₗ[K] (Fin r → K)) (x : MvPolynomial I R) :
    eval 0 (shift f θ x) = f (eval 0 x) := by
  have he : (MvPolynomial.eval 0).comp (shift f θ) = f.comp (eval 0) := by
    apply MvPolynomial.ringHom_ext
    · intro v
      simp [shift]
    · intro i
      simp [shift,form]
  exact DFunLike.congr_fun he x
end

def eps (T : Subalgebra R (MvPolynomial I R)) : T →+* R :=
  (MvPolynomial.eval 0).comp T.val.toRingHom

omit [Fintype I] in
theorem eps_left (T : Subalgebra R (MvPolynomial I R)) :
    LeftInverse (eps T) (algebraMap R T) := by
  intro x
  change MvPolynomial.eval (0 : I → R) (C x) = x
  simp

theorem rank_le (A : Matrix I J R) (f : R →+* K) (hf : Injective f)
    (T : Subalgebra R (MvPolynomial I R)) (ht : ∀ j, form (A.col j) ∈ T) :
    ((A.map f).rank:ℕ∞) ≤ (RingHom.ker (eps T)).height := by
  classical
  obtain ⟨e,θ,hθ⟩ := duals (A.map f)
  let g := (shift f θ).comp T.val.toRingHom
  apply variable_height (eps T) f hf g (fun x => eval_shift f θ x.val)
  intro i
  refine ⟨⟨form (A.col (e i)),ht _⟩,?_⟩
  change shift f θ (form (A.col (e i))) = X i
  rw [shift_form]
  change form (θ ((A.map f).col (e i))) = _
  rw [hθ,form_single]

end Hepta.Height
