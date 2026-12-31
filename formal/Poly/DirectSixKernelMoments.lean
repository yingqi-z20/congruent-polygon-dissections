/- Adapted from ../../heptagon5/formal/Hepta/BoundaryMoments.lean.
   See ../../heptagon5/formal/NOTICE and ../../heptagon5/formal/LICENSE.
   The boundary moments here use the variable n from the outer frame. -/
module

public import Poly.DirectSixKernelEquation
public import Hepta.BoundaryMoments

@[expose] public section

noncomputable section
namespace Poly.DirectSix.Moment
open Hepta Function
open Hepta.Rot (M M_one_move M_two_move M_X M_tips_zero)

variable {n : ℕ}

def A (n : ℕ) (Q : Set ℂ) (k : ℕ) (y : Circle) : ℂ := M k (tips (turn y Q) (rayDir n 0))

theorem finite_A (hn : 5 ≤ n) {Q : Set ℂ} (hp : Region Q) (k : ℕ) : HasFiniteSupport (A n Q k) :=
  (hp.finite_angles (rayDir_ne hn 0)).comp (g := M k) (map_zero _)

theorem odd_A (hn : 5 ≤ n) {Q : Set ℂ} (hp : Region Q) (y : Circle) : A n Q 1 (-y) = -A n Q 1 y := by
  let d := rayDir n 0
  have hd : d ≠ 0 := rayDir_ne hn _
  have ht (z : ℂ) : (tips (turn (-y) Q) d).coeff (-z) = (tips (turn y Q) d).coeff z := by
    rw [(hp.turned _).coeff hd,(hp.turned _).coeff hd,tip_turn,tip_turn,Circle.coe_neg,
        neg_div_neg_eq,div_neg,tip,tip,neg_neg,add_comm]
  change (∑ᶠ z, ((tips (turn (-y) Q) d).coeff z : ℂ) * z ^ 1) =
    -(∑ᶠ z, ((tips (turn y Q) d).coeff z : ℂ) * z ^ 1)
  rw [← finsum_comp_equiv (Equiv.neg ℂ)]
  simp only [Equiv.neg_apply,ht,pow_one,mul_neg,finsum_neg_distrib]

def chi (n : ℕ) (y : Circle) : ℂ := weight (hit n y 0)

open Classical in
theorem chi_ite (n : ℕ) (y : Circle) : chi n y = if y ^ n = 1 then 1 else 0 := by
  have e : (y:ℂ)^n = 1 ↔ y^n = 1 := by
    rw [← Circle.coe_pow,← Circle.coe_one]; exact Circle.coe_injective.eq_iff
  by_cases h : y ^ n = 1 <;> simp [chi,hit,e,h]

theorem chi_count (hn : 0 < n) : HasFiniteSupport (chi n) ∧ ∑ᶠ y, chi n y = n := by
  obtain ⟨hf,he⟩ := hit_count hn (root_primitive hn) (fun _ => 0)
  refine ⟨hf.comp (g := fun a : ℤ => (a : ℂ)) (by simp),?_⟩
  simpa [chi,he] using (map_finsum (Int.castRingHom ℂ) hf).symm

theorem chi_neg_count (hn : 0 < n) : HasFiniteSupport (fun y => chi n (-y)) ∧ ∑ᶠ y, chi n (-y) = n :=
  ⟨HasFiniteSupport.comp_of_injective (g := Neg.neg) (f := chi n) neg_injective (chi_count hn).1,
   (show (∑ᶠ y, chi n (-y)) = ∑ᶠ y, chi n y from finsum_comp_equiv (Equiv.neg Circle)).trans (chi_count hn).2⟩

theorem M_times_hit (n : ℕ) (P : Mass) (k : ℕ) (y : Circle) :
    M k (P * hit n y 0) = M k P * chi n y := by
  unfold chi hit
  split <;> simp


def rhs (n k : ℕ) (y : Circle) :=
  (root n ^ k - 1) * (chi n y + (-1:ℂ)^k * chi n (-y))

variable {D : Dissection n 6} {u : Fin 6 → Circle} {t : Fin 6 → ℂ}

theorem boundaryM (hn : 5 ≤ n) (hf : ∀ i z, D.f i z = (u i:ℂ)*z+t i) (y : Circle) (k : ℕ) :
    ∑ i, M k (X ((y:ℂ) * t i) * tips (turn (y*u i) D.P) (rayDir n 0)) = rhs n k y := by
  have e := congrArg (M k) (direct_equation D hn u t hf 0 y)
  simp only [map_sum,map_add,← Circle.coe_neg,M_times_hit,edge,opp,map_sub,M_X] at e
  rw [e]
  unfold rhs
  simp only [zero_add,pow_zero,pow_one,one_pow]
  rw [neg_pow (root n)]
  ring

theorem first (hn : 5 ≤ n) (hf : ∀ i z, D.f i z = (u i:ℂ)*z+t i) (y : Circle) :
    ∑ i, A n D.P 1 (y*u i) = rhs n 1 y := by
  rw [← boundaryM hn hf]
  exact Finset.sum_congr rfl fun i _ =>
    (M_one_move (M_tips_zero (D.shape.turned _) (rayDir_ne hn _)) _).symm

theorem second (hn : 5 ≤ n) (hf : ∀ i z, D.f i z = (u i:ℂ)*z+t i) (y : Circle) :
    (∑ i, A n D.P 2 (y*u i)) + ∑ i, 2 * ((y:ℂ) * t i) * A n D.P 1 (y*u i) =
      rhs n 2 y := by
  rw [← boundaryM hn hf,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ =>
    (M_two_move (M_tips_zero (D.shape.turned _) (rayDir_ne hn _)) _).symm

end Poly.DirectSix.Moment
