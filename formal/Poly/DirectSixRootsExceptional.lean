module

public import Poly.DirectSixRootsPair

@[expose] public section

/-! The exceptional six-term vanishing sum. -/

noncomputable section
namespace Poly.DirectSix
open Hepta Complex Roots Modes Finset

/-- For n prime to 6 the only six-term zero sum destroyed by raising
to the n-th power is the four fifth roots and two sixth roots, up to
a common factor and a reordering. -/
theorem exceptional {n : ℕ} (ho : Odd n) (h3 : ¬3∣n) (x : Fin 6 → ℂ)
    (hx : ∀ i, IsOfFinOrder (x i)) (hs : ∑ i, x i=0) (hnz : ∑ i, x i ^ n ≠ 0) :
    5 ∣ n ∧ ∃ (e : Equiv.Perm (Fin 6)) (r : ℂ), ∀ i, x (e i) = r * root 30 ^ exponents i := by
  let u (i) := x i / x 0
  have hxn := period_pos hx
  have hx0 : x 0 ≠ 0 := by
    intro e
    have h := period_power x 0
    rw [e,zero_pow hxn.ne'] at h
    exact zero_ne_one h
  have h0 : u 0 = 1 := div_self hx0
  have hu' (i) : u i ^ period x = 1 := by
    unfold u
    rw [div_pow,period_power,period_power,div_one]
  have hu (i) := norm_eq_one_of_pow_eq_one (hu' i) hxn.ne'
  have hm := period_pos fun i => isOfFinOrder_iff_pow_eq_one.mpr ⟨_,hxn,hu' i⟩
  have hs' : ∑ i, u i = 0 := by unfold u; rw [← sum_div,hs,zero_div]
  have hn : ∑ i, u i ^ n ≠ 0 := by
    simp only [u,div_pow,← sum_div]
    exact div_ne_zero hnz (pow_ne_zero _ hx0)
  obtain ⟨p,hp,hl,hd,t,he⟩ := shared_prime ho h3 hm u (period_power u) hs' hn
  obtain ⟨rfl,S,ha,hc⟩ := five_classes ho h3 hu h0 hs' hn hm hp hl he
  obtain ⟨f,hf⟩ := pattern S ha hc
  obtain ⟨e,r,hr⟩ := resolve_pattern hu f hf
  refine ⟨hd,e,x 0*r,fun i => ?_⟩
  rw [mul_assoc,← hr]
  exact (mul_div_cancel₀ _ hx0).symm

end Poly.DirectSix
