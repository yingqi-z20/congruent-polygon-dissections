module

public import Poly.SignedRouteA
public import Poly.SignedRouteB
public import Poly.SignedRouteC

@[expose] public section

/-! The two short path families from §1 of families/环面流.md.
For each sufficiently large fixed multiple h of 12, a common length
bound works at every order n divisible by p*q*h. -/

noncomputable section
namespace Poly.Signed
open Flow Hepta Complex Set

variable {p q n h : ℕ}

theorem order_ge (hn : 0 < n) (hd : p*q*h ∣ n) : h ≤ n :=
  Nat.le_of_dvd hn ((Nat.dvd_mul_left h (p*q)).trans hd)

/-- The canonical graph at admissible orders, including the two
required divisibility proofs for the cyclic layer actions. -/
def layerGraph (t : ℝ) (hh : 3 ≤ h) (hn : 0 < n) (hd : p*q*h ∣ n) : Graph n p q where
  s := t
  hn := hh.trans (order_ge hn hd)
  hp := (Nat.dvd_mul_right p q).trans ((Nat.dvd_mul_right (p*q) h).trans hd)
  hq := (Nat.dvd_mul_left q p).trans ((Nat.dvd_mul_right (p*q) h).trans hd)

theorem uniform_routes (p q : ℕ) [NeZero p] [NeZero q] (hc : p.Coprime q)
    {t : ℝ} (ht : 1 < t) (hu : t < radiusRatio p q)
    (hd : max (t-1) (radiusRatio p q-t) < 1) :
    ∃ H : ℕ, 3 ≤ H ∧ ∀ h : ℕ, H ≤ h → 12 ∣ h →
      ∃ L : ℕ, ∀ {n : ℕ} (G : Graph n p q), G.s = (t:ℂ) →
        p*q*h ∣ n → Nonempty (G.Routes L) := by
  let r := min 1 (min (t-1) (radiusRatio p q-t))
  have hr : 0 < r := lt_min zero_lt_one (lt_min (sub_pos.mpr ht) (sub_pos.mpr hu))
  let ρ := r/40
  have hρ : 0 < ρ := by unfold ρ; positivity
  have he : 20*ρ < r := by unfold ρ; linarith
  have ht' := zero_lt_one.trans ht
  obtain ⟨B,hB⟩ := Graph.small_routes p q hc ht' hρ
  obtain ⟨C,hC⟩ := Graph.access_three p q hρ he hd
  refine ⟨3+B+C,by omega,?_⟩
  intro h hh h12
  refine ⟨Graph.Square.routeCost ρ t h 3,?_⟩
  intro n G hs hn
  have h₀ := lt_of_lt_of_le (by decide : 0 < 3) G.hn
  let _ : NeZero n := ⟨h₀.ne'⟩
  have h₁ := order_ge h₀ hn
  obtain ⟨hf,ha⟩ := hC G hs (by omega)
  have hb := hB h (by omega) h12 G hs hn hf
  exact ⟨Graph.Square.routes hρ ht' (by omega) hf ha hb⟩

end Poly.Signed
