module
public import Hepta.Kernel
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

@[expose] public section
noncomputable section
namespace Hepta
open Function Finset Matrix

/-! Transposition over the group ring itself. Restriction to a finite
invariant set is enough, even when the full set of views is infinite. -/
variable {Y : Type*} {a : Fin 5 → Equiv.Perm Y} {s : Fin 5 → Y → ℂ}

abbrev Left (a : Fin 5 → Equiv.Perm Y) (s : Fin 5 → Y → ℂ) (w : Y → Mass) :=
  Kernel (fun i => (a i).symm) (fun i => s i ∘ (a i).symm) w

private theorem transpose_finite [Fintype Y] {F : Y → Mass}
    (hn : F ≠ 0) (he : ∀ y, act a s F y = 0) : ∃ w, Left a s w := by
  classical
  let M : Matrix Y Y Mass :=
    fun y z => ∑ i, if a i y = z then X (s i y) else 0
  have hM : M *ᵥ F = 0 := by
    funext y
    change (∑ z, M y z * F z) = 0
    simp only [M,sum_mul,ite_mul,zero_mul]
    rw [sum_comm]
    simpa only [sum_ite_eq,mem_univ,ite_true,act] using he y
  obtain ⟨w,hw,h⟩ := exists_vecMul_eq_zero_iff.mpr (exists_mulVec_eq_zero_iff.mp ⟨F,hn,hM⟩)
  refine ⟨w, Set.toFinite _, hw,fun y => ?_⟩
  have hv := congrFun h y
  change (∑ z, w z * M z y) = 0 at hv
  simp only [M,mul_sum,mul_ite,mul_zero,← Equiv.eq_symm_apply] at hv
  rw [sum_comm] at hv
  simpa only [sum_ite_eq',mem_univ,ite_true,act,Function.comp_apply,mul_comm] using hv

theorem Kernel.on_finite_fiber {F : Y → Mass} (h : Kernel a s F)
    (P : Y → Prop) (hp : {y | P y}.Finite)
    (hi : ∀ i y, P (a i y) ↔ P y) {y₀} (hy : P y₀) (hn : F y₀ ≠ 0) :
    ∃ w, Left a s w ∧ ∀ y, w y ≠ 0 → P y := by
  classical
  let : Fintype {y // P y} := hp.fintype
  let A := fun i => (a i).subtypePerm (hi i)
  let B := fun i (z : {y // P y}) => s i z.val
  let f := fun z : {y // P y} => F z.val
  have hl : f ≠ 0 := fun e => hn (congrFun e ⟨y₀,hy⟩)
  have he (z) : act A B f z = 0 := h.step z.val
  obtain ⟨w,hw⟩ := transpose_finite hl he
  let W := fun y => if h : P y then w ⟨y,h⟩ else 0
  have ha (z : {y // P y}) : W z.val = w z := dite_eq_left z.property
  have hs (y) (h' : W y ≠ 0) : P y := by_contra fun hh => h' (dite_eq_right hh)
  refine ⟨W,⟨hp.subset (fun _ h' => hs _ h'), ?_, ?_⟩, hs⟩
  · intro e
    exact hw.live (funext (fun z => (ha z).symm.trans (congrFun e z.val)))
  · intro y
    by_cases h' : P y
    · let z : {y // P y} := ⟨y,h'⟩
      rw [← hw.step z]
      apply sum_congr rfl
      intro i _
      have he' : ((A i).symm z).val = (a i).symm y := by
        apply (a i).injective
        rw [Equiv.apply_symm_apply]
        exact congrArg Subtype.val ((A i).apply_symm_apply z)
      simp only [Function.comp_apply,B,← he',ha]
    · apply sum_eq_zero
      intro i _
      have hi' : ¬P ((a i).symm y) :=
        fun h'' => h' (by simpa using (hi i _).mpr h'')
      simp [W,hi']

theorem left_dot {w : Y → Mass} (h : Left a s w) (F : Y → Mass) :
    (∑ᶠ y, w y * act a s F y) = 0 := by
  have hf (i) (_ : i ∈ univ) : HasFiniteSupport (fun y => w y * (X (s i y) * F (a i y))) :=
    h.finite.fun_mul_left _
  have ht (i) (_ : i ∈ univ) : HasFiniteSupport (fun z =>
    X (s i ((a i).symm z)) * w ((a i).symm z) * F z) :=
    ((HasFiniteSupport.comp_of_injective (f := w) (g := (a i).symm)
      (a i).symm.injective h.finite).fun_mul_right _).fun_mul_left _
  have he (i) : (∑ᶠ y, w y * (X (s i y) * F (a i y))) =
      (∑ᶠ z, X (s i ((a i).symm z)) * w ((a i).symm z) * F z) := by
    rw [← finsum_comp_equiv (a i).symm]
    simp only [Equiv.apply_symm_apply,mul_left_comm (w _),mul_assoc]
  simp only [act,mul_sum]
  rw [finsum_sum_comm univ _ hf]
  simp_rw [he]
  rw [sum_finsum_comm univ _ ht]
  simp only [← sum_mul]
  change ∑ᶠ z, act (fun i => (a i).symm) (fun i => s i ∘ (a i).symm) w z * F z = 0
  simp [h.step]

end Hepta
