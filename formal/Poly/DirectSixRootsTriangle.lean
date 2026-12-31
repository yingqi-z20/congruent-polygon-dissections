module

public import Poly.DirectSixRootsCube
public import Poly.DirectSixRootsPair

@[expose] public section

/-! Six vanishing roots of odd order form two equilateral triangles,
with multiplicity. -/

noncomputable section
namespace Poly.DirectSix
open Hepta Complex Roots Finset

namespace Roots

private def front (i j : Fin 6) : Equiv.Perm (Fin 6) :=
  (Equiv.swap 2 (Equiv.swap 1 i j)).trans (Equiv.swap 1 i)

private theorem front_data (i j : Fin 6) (hi : i ≠ 0) (hj : j ≠ 0) (hij : i ≠ j) :
    front i j 0 = 0 ∧ front i j 1 = i ∧ front i j 2 = j := by
  revert hi hj hij i j
  decide +kernel

private theorem remaining {x : Fin 6 → ℂ} (hx : ∀ i, ‖x i‖ = 1) (hs : ∑ i, x i = 0)
    (e : Equiv.Perm (Fin 6)) (h₁ : x (e 1) = x (e 0) * root 3)
    (h₂ : x (e 2) = x (e 0) * root 3 ^ 2) :
    ∃ f : Equiv.Perm (Fin 6), x (f 1) = x (f 0) * root 3 ∧
      x (f 2) = x (f 0) * root 3 ^ 2 ∧ x (f 4) = x (f 3) * root 3 ∧
      x (f 5) = x (f 3) * root 3 ^ 2 := by
  have he : ∑ i, x (e i) = 0 := (Equiv.sum_comp e _).trans hs
  simp [Fin.sum_univ_succ] at he
  have ht : x (e 4) + x (e 5) = -x (e 3) := by
    linear_combination he - h₁ - h₂ - x (e 0) * root3_sum
  have hr : ‖-x (e 3)‖ = 1 := by rw [norm_neg,hx]
  have hp : -root 3 + -root 3 ^ 2 = 1 := by linear_combination -root3_sum
  have hm : -root 3 * -root 3 ^ 2 = 1 := by
    rw [neg_mul_neg,← pow_succ']
    exact (root_primitive (by decide : 0<3)).pow_eq_one
  rcases companions (hx _) (hx _) hr ht hp hm with ⟨h₄,h₅⟩|⟨h₄,h₅⟩
  · rw [neg_mul_neg] at h₄ h₅
    exact ⟨e,h₁,h₂,h₄,h₅⟩
  · rw [neg_mul_neg] at h₄ h₅
    refine ⟨(Equiv.swap 4 5).trans e,?_,?_,?_,?_⟩ <;>
      simp only [Equiv.trans_apply,Equiv.swap_apply_def] <;> norm_num <;> assumption

theorem triangles (x : Fin 6 → ℂ) (hx : ∀ i, ‖x i‖ = 1)
    (hs : ∑ i, x i = 0) (hs₂ : ∑ i, x i ^ 2 = 0) :
    ∃ e : (Fin 2 × Fin 3) ≃ Fin 6, ∀ i j,
      x (e (i,j)) = x (e (i,0)) * root 3 ^ j.val := by
  have h (k) : (x 0 * root 3 ^ k)^3 = x 0 ^ 3 := by
    rw [mul_pow,root_pow_n (by decide),mul_one]
  obtain ⟨i,hi⟩ := Cube.exists_of_cube x hx hs hs₂ (h 1)
  obtain ⟨j,hj⟩ := Cube.exists_of_cube x hx hs hs₂ (h 2)
  have h0 : x 0 ≠ 0 := by intro e; have hn := hx 0; simp [e] at hn
  have hinj {a b : Fin 6} {k l : ℕ} (hk : k < 3) (hl : l < 3)
      (ha : x a = x 0 * root 3 ^ k) (hb : x b = x 0 * root 3 ^ l)
      (hne : k ≠ l) : a ≠ b := by
    rintro rfl
    exact hne ((root_primitive (by decide : 0<3)).pow_inj hk hl
      (mul_left_cancel₀ h0 (ha.symm.trans hb)))
  have hz : x 0 = x 0 * root 3 ^ 0 := by simp
  obtain ⟨hf₀,hf₁,hf₂⟩ := front_data i j (hinj (by decide) (by decide) hi hz (by decide))
    (hinj (by decide) (by decide) hj hz (by decide))
    (hinj (by decide) (by decide) hi hj (by decide))
  obtain ⟨e,h₁,h₂,h₄,h₅⟩ := remaining hx hs (front i j)
    (by rw [hf₀,hf₁,hi,pow_one]) (by rw [hf₀,hf₂,hj])
  refine ⟨finProdFinEquiv.trans e,fun a b => ?_⟩
  fin_cases a <;> fin_cases b
  · simp
  · change x (e 1) = x (e 0) * root 3 ^ 1
    rw [pow_one,h₁]
  · exact h₂
  · simp
  · change x (e 4) = x (e 3) * root 3 ^ 1
    rw [pow_one,h₄]
  · exact h₅

end Roots

theorem odd_triangles {q : ℕ} (hq : Odd q) (x : Fin 6 → ℂ)
    (hx : ∀ i, x i ^ q = 1) (hs : ∑ i, x i=0) :
    3 ∣ q ∧ ∃ e : (Fin 2 × Fin 3) ≃ Fin 6, ∀ i j,
      x (e (i,j)) = x (e (i,0)) * root 3 ^ j.val := by
  have hq' : 0<q := by obtain ⟨k,h⟩ := hq; omega
  have hs₂ := coprime_sum hq' (Nat.coprime_two_left.mpr hq) x hx hs
  obtain ⟨e,he⟩ := triangles x (fun i => norm_eq_one_of_pow_eq_one (hx i) hq'.ne') hs hs₂
  refine ⟨(root_primitive (by decide : 0<3)).dvd_of_pow_eq_one q ?_,e,he⟩
  have h := hx (e (0,1))
  rwa [he,show (1:Fin 3).val = 1 by rfl,pow_one,mul_pow,hx,one_mul] at h

end Poly.DirectSix
