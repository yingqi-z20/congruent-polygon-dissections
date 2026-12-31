module

public import Poly.DirectSixModesNormal
public import Poly.DirectSixModesTriangle
public import Poly.DirectSixShort
public import Poly.DirectSixKernel

@[expose] public section

/-! The only singular modes of a normalized hypothetical dissection
have order 30 on its actual cyclic group of rotations. -/

noncomputable section
namespace Poly.DirectSix
open Hepta Finset Modes

variable {n : ℕ}

theorem classify_of (hE : Exceptional n) (hT : Triangles)
    (u : Fin 6 → ℂ) (h0 : u 0 = 1) (hu : ∀ i, IsOfFinOrder (u i)) (O : Prop)
    (hgood : ∀ j : ℕ, (O → Odd j) → ∑ i, u i ^ (n*j) ≠ 0)
    (hex : ∃ j : ℕ, (O → Odd j) ∧ ∑ i, u i ^ j = 0) :
    5 ∣ n ∧ ∃ m : ℕ, 0 < m ∧ 30 ∣ m ∧
      ∃ (e : Equiv.Perm (Fin 6)) (r : ℂ) (b : Fin 6 → ℕ), ‖r‖=1 ∧
        (∀ i, u (e i) = r * root m ^ b i) ∧ (∀ i, b i < m) ∧
        (∀ i, b i % 30 = exponents i) ∧ b 5=25 ∧
        ∀ j : ℕ, (∑ i, (root m ^ b i) ^ j = 0) → orderOf (root m ^ j) = 30 := by
  obtain ⟨j,hj,hs⟩ := hex
  obtain ⟨h5,hp,e,r,he⟩ := good_order hE hu h0 (hgood j hj) hs
  have hm := period_pos hu
  obtain ⟨h30,d,s,b,hunit,hd,hb,hx,h25⟩ := Modes.normalize hm (period_power u) hp e r he
  refine ⟨h5,period u,hm,h30,d,s,b,hunit,hd,hb,hx,h25,?_⟩
  intro k hk
  have hk' : ∑ i, u i ^ k = 0 := by
    rw [← Equiv.sum_comp d]
    simp only [hd,mul_pow,← mul_sum,hk,mul_zero]
  have hodd : O → Odd k := by
    intro hO
    by_contra h
    exact even_regular hT (hj hO) hp (Nat.not_odd_iff_even.mp h) b hx hk
  exact (good_order hE hu h0 (hgood k hodd) hk').2.1.eq_orderOf.symm

theorem angles (hE : Exceptional n) (hT : Triangles) (D : Dissection n 6)
    (hn : 5 ≤ n) (ho : Odd n) (h3 : ¬3∣n) (u : Fin 6 → Circle) (t : Fin 6 → ℂ)
    (h0 : u 0 = 1) (hf : ∀ i z, D.f i z = (u i:ℂ)*z + t i) :
    5 ∣ n ∧ ∃ m : ℕ, 0 < m ∧ 30 ∣ m ∧
      ∃ (e : Equiv.Perm (Fin 6)) (r : ℂ) (b : Fin 6 → ℕ), ‖r‖=1 ∧
        (∀ i, (u (e i):ℂ) = r * root m ^ b i) ∧ (∀ i, b i < m) ∧
        (∀ i, b i % 30 = exponents i) ∧ b 5=25 ∧
        ∀ j : ℕ, (∑ i, (root m ^ b i) ^ j = 0) → orderOf (root m ^ j) = 30 := by
  obtain ⟨O,f,hs,hne,hker,hodd,hgood⟩ := modes D hn ho h3 u t hf
  obtain ⟨hu,hex⟩ := finite_directions ho h3 u h0 O f hs hne hker hodd hgood
  exact classify_of hE hT (fun i => (u i:ℂ)) (by simp [h0]) hu O hgood hex

end Poly.DirectSix
