module
public import Hepta.Equation
public import Hepta.Balance

@[expose] public section
noncomputable section
namespace Hepta.Rot
open Set Function Complex AddMonoidAlgebra
open scoped ComplexConjugate

/-! The first two moments of a boundary column, including its translation terms. -/

def M (k : ℕ) : Mass →+ ℂ where
  toFun P := moment k P.coeff
  map_zero' := by simp
  map_add' P Q := by
    rw [coeff_add]
    exact moment_add P.coeff.hasFiniteSupport Q.coeff.hasFiniteSupport k

theorem M_X (k : ℕ) (x : ℂ) : M k (X x) = x ^ k := by
  change (∑ᶠ z, ((X x).coeff z : ℂ) * z ^ k) = _
  rw [finsum_eq_single _ x (fun _ h => by simp [X,h])]
  simp [X]

theorem M_tips_zero {Q : Set ℂ} {d : ℂ} (hQ : Region Q) (hd : d ≠ 0) :
    M 0 (tips Q d) = 0 := by
  change (∑ᶠ z, ((tips Q d).coeff z : ℂ) * z ^ 0) = _
  simp only [hQ.coeff hd,pow_zero,mul_one]
  simpa [hQ.tip_total hd] using (map_finsum (Int.castRingHom ℂ) (hQ.finite_tip hd)).symm

theorem M_move (P : Mass) (k : ℕ) (t : ℂ) :
    M k (X t * P) = ∑ z ∈ P.coeff.hasFiniteSupport.toFinset, (P.coeff z : ℂ) * (z+t)^k := by
  change (∑ᶠ z, ((X t * P).coeff z : ℂ) * z ^ k) = _
  rw [← finsum_comp_equiv (Equiv.addRight t)]
  simp only [Equiv.coe_addRight,shift_coeff,add_sub_cancel_right]
  exact on_support P.coeff.hasFiniteSupport (fun z => (z+t)^k)

theorem M_one_move {P : Mass} (hP : M 0 P = 0) (t : ℂ) : M 1 (X t * P) = M 1 P := by
  have h : M 1 (X t * P) = M 1 P + t * M 0 P := by
    rw [M_move,show M 1 P = M 1 (X 0 * P) by simp,show M 0 P = M 0 (X 0 * P) by simp,
      M_move,M_move,Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intros; ring
  rw [h,hP,mul_zero,add_zero]

theorem M_two_move {P : Mass} (hP : M 0 P = 0) (t : ℂ) :
    M 2 (X t * P) = M 2 P + 2 * t * M 1 P := by
  have h : M 2 (X t * P) = M 2 P + 2 * t * M 1 P + t^2 * M 0 P := by
    have hz (k : ℕ) : M k P = ∑ z ∈ P.coeff.hasFiniteSupport.toFinset,
        (P.coeff z : ℂ) * (z+0)^k := by simpa using M_move P k 0
    rw [M_move,hz,hz,hz,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intros; ring
  rw [h,hP,mul_zero,add_zero]

def A (Q : Set ℂ) (k : ℕ) (y : Circle) : ℂ := M k (tips (turn y Q) (rayDir 7 0))

theorem finite_A {Q : Set ℂ} (hp : Region Q) (k : ℕ) : HasFiniteSupport (A Q k) :=
  (hp.finite_angles (rayDir_ne (by decide : 5 ≤ 7) 0)).comp (g := M k) (map_zero _)

theorem odd_A {Q : Set ℂ} (hp : Region Q) (y : Circle) : A Q 1 (-y) = -A Q 1 y := by
  let d := rayDir 7 0
  have hd : d ≠ 0 := rayDir_ne (by decide) _
  have ht (z : ℂ) : (tips (turn (-y) Q) d).coeff (-z) = (tips (turn y Q) d).coeff z := by
    rw [(hp.turned _).coeff hd,(hp.turned _).coeff hd,tip_turn,tip_turn,Circle.coe_neg,
        neg_div_neg_eq,div_neg,tip,tip,neg_neg,add_comm]
  change (∑ᶠ z, ((tips (turn (-y) Q) d).coeff z : ℂ) * z ^ 1) =
    -(∑ᶠ z, ((tips (turn y Q) d).coeff z : ℂ) * z ^ 1)
  rw [← finsum_comp_equiv (Equiv.neg ℂ)]
  simp only [Equiv.neg_apply,ht,pow_one,mul_neg,finsum_neg_distrib]

def chi (y : Circle) : ℂ := weight (hit 7 y 0)

open Classical in
theorem chi_ite (y : Circle) : chi y = if y ^ 7 = 1 then 1 else 0 := by
  have e : (y:ℂ)^7 = 1 ↔ y^7 = 1 := by
    rw [← Circle.coe_pow,← Circle.coe_one]; exact Circle.coe_injective.eq_iff
  by_cases h : y ^ 7 = 1 <;> simp [chi,hit,e,h]

theorem chi_count : HasFiniteSupport chi ∧ ∑ᶠ y, chi y = 7 := by
  obtain ⟨hf,he⟩ := hit_count (by decide : 0 < 7) (root_primitive (by decide)) (fun _ => 0)
  refine ⟨hf.comp (g := fun a : ℤ => (a : ℂ)) (by simp),?_⟩
  simpa [chi,he] using (map_finsum (Int.castRingHom ℂ) hf).symm

theorem chi_neg_count : HasFiniteSupport (fun y => chi (-y)) ∧ ∑ᶠ y, chi (-y) = 7 :=
  ⟨HasFiniteSupport.comp_of_injective (g := Neg.neg) (f := chi) neg_injective chi_count.1,
   (show (∑ᶠ y, chi (-y)) = ∑ᶠ y, chi y from finsum_comp_equiv (Equiv.neg Circle)).trans chi_count.2⟩

theorem M_times_hit (P : Mass) (k : ℕ) (y : Circle) :
    M k (P * hit 7 y 0) = M k P * chi y := by
  unfold chi hit
  split <;> simp

def D (u : Fin 5 → Circle) (t : Fin 5 → ℂ) (i : Fin 5) : Placement :=
  ⟨false, u i, t i⟩

def rhs (k : ℕ) (y : Circle) :=
  (root 7 ^ k - 1) * (chi y + (-1:ℂ)^k * chi (-y))

variable {L : Layout 7} {u : Fin 5 → Circle} {t : Fin 5 → ℂ}

theorem boundaryM (h : L.realizes (D u t)) (y : Circle) (k : ℕ) :
    ∑ i, M k (X ((y:ℂ) * t i) * tips (turn (y*u i) L.P) (rayDir 7 0)) = rhs k y := by
  have e := congrArg (M k) (L.equation h 0 (false, y))
  have hf (i : Fin 5) : (D u t i).perm (false,y) = (false,y*u i) := rfl
  simp only [act,hf,Layout.boundary,Placement.vec,vect,Bool.false_eq_true,ite_false,
     view,reflect,map_sum,map_add,← Circle.coe_neg,M_times_hit,edge,opp,map_sub,M_X] at e
  rw [show (∑ i, M k (X ((y:ℂ) * t i) * tips (turn (y*u i) L.P) (rayDir 7 0))) = _ from e]
  unfold rhs
  simp only [zero_add,pow_zero,pow_one,one_pow]
  rw [neg_pow (root 7)]
  ring

theorem first (h : L.realizes (D u t)) (y : Circle) :
    ∑ i, A L.P 1 (y*u i) = rhs 1 y := by
  rw [← boundaryM h]
  exact Finset.sum_congr rfl fun i _ =>
    (M_one_move (M_tips_zero (L.shape.turned _) (rayDir_ne (by decide) _)) _).symm

theorem second (h : L.realizes (D u t)) (y : Circle) :
    (∑ i, A L.P 2 (y*u i)) + ∑ i, 2 * ((y:ℂ) * t i) * A L.P 1 (y*u i) = rhs 2 y := by
  rw [← boundaryM h,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ =>
    (M_two_move (M_tips_zero (L.shape.turned _) (rayDir_ne (by decide) _)) _).symm

end Hepta.Rot
