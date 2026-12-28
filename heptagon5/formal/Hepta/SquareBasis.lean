module
public import Hepta.Substitute

@[expose] public section
namespace Hepta.Pack
open Complex
open scoped ComplexConjugate


open Polynomial

/-- The tangent coordinate need not have a fixed value. We prescribe its
image under a linear functional, without asking for an algebra morphism. -/
theorem tangent (t : ℂ) :
    ∃ (A : Type) (_ : CommRing A) (_ : Algebra ℂ A) (e : A) (f : A →ₗ[ℂ] ℂ),
      e^2=0 ∧ f 1=1 ∧ f e=t := by
  let g : ℂ[X] := Polynomial.X^2
  have hg : g.Monic := monic_X_pow 2
  let B := AdjoinRoot.powerBasis' hg
  have h : B.dim = 2 := by rw [show B.dim = _ from AdjoinRoot.powerBasis'_dim hg]; simp [g]
  let v : Fin B.dim → ℂ := fun i => if i.val = 0 then 1 else t
  let e := AdjoinRoot.root g
  refine ⟨AdjoinRoot g,inferInstance,inferInstance,e,B.basis.constr ℂ v,?_,?_,?_⟩
  · have he : aeval e g = 0 := by rw [AdjoinRoot.aeval_eq,AdjoinRoot.mk_self]
    change aeval e (Polynomial.X^2) = 0 at he
    rwa [map_pow,aeval_X] at he
  · let i : Fin B.dim := ⟨0,by omega⟩
    have hi : B.basis i=1 := by rw [B.basis_eq_pow]; exact pow_zero _
    rw [← hi,B.basis.constr_basis]; rfl
  · let i : Fin B.dim := ⟨1,by omega⟩
    have hi : B.basis i=e := by
      rw [B.basis_eq_pow]
      change (AdjoinRoot.powerBasis' hg).gen ^ 1 = e
      rw [pow_one,AdjoinRoot.powerBasis'_gen]
    rw [← hi,B.basis.constr_basis]; rfl

variable {A : Type*} [CommRing A] [Algebra ℂ A]

theorem scalar_image {f : A →ₗ[ℂ] ℂ} (h : f 1=1) (u : ℂ) :
    f (algebraMap ℂ A u) = u := by
  rw [Algebra.algebraMap_eq_smul_one,map_smul,h,smul_eq_mul,mul_one]

theorem scalar_product (f : A →ₗ[ℂ] ℂ) (u : ℂ) (x : A) :
    f (algebraMap ℂ A u * x) = u * f x := by
  rw [← Algebra.smul_def,map_smul,smul_eq_mul]

end Hepta.Pack
