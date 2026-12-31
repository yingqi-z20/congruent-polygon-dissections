module

public import Hepta.Balance

@[expose] public section

/-! Exact evaluation of a weighted sum of endpoint jumps on an odd
regular polygon. Exactly one of the two opposite directions can occur. -/

noncomputable section
namespace Poly
open Hepta Set Complex Function

theorem tip_pair_weight {G : Type*} [AddCommGroup G] (w : ℂ → G) (a b : ℂ) :
    (∑ᶠ z, (bit (z = b) - bit (z = a)) • w z) = w b - w a := by
  have hs (x : ℂ) : HasFiniteSupport (fun z => bit (z = x) • w z) := by
    apply (finite_singleton x).subset
    intro z hz
    exact show z = x from by_contra fun hn => hz (by simp [bit_false hn])
  have h (x : ℂ) : (∑ᶠ z, bit (z = x) • w z) = w x := by
    rw [finsum_eq_single _ x (fun _ hn => by simp [bit_false hn]), bit_true rfl, one_smul]
  simp only [sub_smul, finsum_sub_distrib (hs b) (hs a), h]

theorem tip_frame_eval {n : ℕ} (hn : 5 ≤ n) (ho : Odd n) (hb : Body (frame n 1))
    (y : Circle) (w : ℂ → ℂ) :
    (∑ᶠ z : ℂ, tip (frame n 1) z ((y:ℂ)*(root n-1)) • w z) =
      if (y:ℂ)^n = 1 then w (y * root n) - w (y : ℂ)
      else if (-(y:ℂ))^n = 1 then w ((-(y:ℂ)) * root n) - w (-(y : ℂ))
      else 0 := by
  have hv : -dir n y = dir n (-(y:ℂ)) := by rw [dir, dir, neg_mul]
  have hy := Circle.norm_coe y
  have hn' : ‖-(y:ℂ)‖ = 1 := by rwa [norm_neg]
  change (∑ᶠ z : ℂ, tip (frame n 1) z (dir n y) • w z) = _
  simp only [tip_body hb _ (dir_ne hn (Circle.coe_ne_zero y)), hv,
    frame_bottom hn norm_one hy, frame_bottom hn norm_one hn', one_pow]
  by_cases h : (y:ℂ)^n = 1
  · have h' : (-(y:ℂ))^n ≠ 1 := by rw [ho.neg_pow, h]; norm_num
    simp only [h, ↓reduceIte, h', add_zero, tip_pair_weight]
  · by_cases h' : (-(y:ℂ))^n = 1
    · simp only [h, ↓reduceIte, h', zero_add, tip_pair_weight]
    · simp [h, h']

end Poly
