module
public import Hepta.Mirror

@[expose] public section
noncomputable section
namespace Hepta.Mirror
open Function Finset Complex
open scoped ComplexConjugate

/-! Opposite circulant operators have equal kernels. The argument works
on the entire circle for functions of finite support. -/

def coeff (a : Placement) : ℂ := signTerm a.rev 1

theorem sign_eq (a : Placement) (x : ℂ) : signTerm a.rev x = coeff a * x := by
  simp [coeff,signTerm]

def C (q : Fin 3 → Placement) (b : Bool) (f : Circle → ℂ) (y : Circle) :=
  ∑ i, coeff (q i) * f (prev b (q i) y)

variable {q : Fin 3 → Placement} {f : Circle → ℂ}

theorem finite_prev (hf : HasFiniteSupport f) (b : Bool) (a : Placement) :
    HasFiniteSupport (fun y => f (prev b a y)) :=
  HasFiniteSupport.comp_of_injective (f := f) (g := Equiv.divRight (swapInv b a.alignedU))
    (Equiv.divRight _).injective hf

theorem finite_C (hf : HasFiniteSupport f) (q : Fin 3 → Placement) (b : Bool) :
    HasFiniteSupport (C q b f) :=
  HasFiniteSupport.sum (f := fun i y => coeff (q i) * f (prev b (q i) y))
    (fun _ => (finite_prev hf _ _).fun_mul_right _) _

theorem commute_C (q : Fin 3 → Placement) (f : Circle → ℂ) (y : Circle) :
    C q true (C q false f) y = C q false (C q true f) y := by
  simp only [C,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  rw [mul_left_comm]
  simp only [prev,div_right_comm]

theorem dot_C (hf : HasFiniteSupport f) (g : Circle → ℂ) :
    (∑ᶠ y, C q false f y * g y) = ∑ᶠ y, f y * C q true g y := by
  have hf₀ (i) (_ : i ∈ univ) : HasFiniteSupport
      (fun y => coeff (q i) * f (prev false (q i) y) * g y) :=
    ((finite_prev hf _ _).fun_mul_right _).fun_mul_left _
  have hf₁ (i) (_ : i ∈ univ) : HasFiniteSupport
      (fun y => f y * (coeff (q i) * g (prev true (q i) y))) := hf.fun_mul_left _
  simp only [C,sum_mul,mul_sum]
  rw [finsum_sum_comm univ _ hf₀, finsum_sum_comm univ _ hf₁]
  apply sum_congr rfl
  intro i _
  rw [← finsum_comp_equiv (Equiv.mulRight (q i).alignedU)]
  simp [prev,mul_assoc,mul_left_comm]

theorem normal (hf : HasFiniteSupport f) (h : ∀ y, C q true f y = 0) :
    ∀ y, C q false f y = 0 := by
  let g := fun y => conj (C q false f y)
  have hC (y) : C q true g y = 0 := by
    have he : C q true g y = conj (C q true (C q false f) y) := by
      simp [C,g,coeff,signTerm,apply_ite (starRingEnd ℂ)]
    rw [he,commute_C]
    rw [show C q true f = 0 from funext h]
    simp [C]
  have ha := dot_C (q := q) hf g
  simp only [hC,mul_zero,finsum_zero,g,mul_conj] at ha
  have hs : HasFiniteSupport (fun y => normSq (C q false f y)) :=
    (finite_C hf q _).comp (map_zero normSq)
  have ht : (∑ᶠ y, normSq (C q false f y)) = 0 := by
    apply ofReal_injective
    exact (map_finsum ofRealHom hs).trans (ha.trans ofReal_zero.symm)
  intro y
  by_contra hn
  have hp := finsum_pos (fun y => normSq_nonneg (C q false f y))
    ⟨y,lt_of_le_of_ne (normSq_nonneg _) (Ne.symm (mt normSq_eq_zero.mp hn))⟩ hs
  exact hp.ne' ht

end Hepta.Mirror
