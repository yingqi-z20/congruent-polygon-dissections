module

public import Poly.SignedFlows
public import Poly.SignedRoute

@[expose] public section

/-! The signed integer flow theorem of families/有符号分割.md.
The short paths of families/环面流.md §1 are now constructed at every
admissible order. The flow may take negative values. -/

noncomputable section
namespace Poly.Signed
open Flow Set Hepta Complex

/-- For coprime positive p and q in the stated radius range, choose
the scale once. For every sufficiently large fixed multiple h of
12*conductor, both the route bound L and the complexity exponent B
are fixed before n. No path, flow, or auxiliary identity is assumed. -/
theorem signed_flow_complete (p q : ℕ) [NeZero p] [NeZero q] (hc : p.Coprime q)
    (hr : radiusRatio p q < 3) {ε : ℝ} (hε : 0 < ε) :
    ∃ a b : ℤ, let t := stepSize q a b
      0 < param a b ∧ 1 < t ∧ t < radiusRatio p q ∧ max (t-1) (radiusRatio p q-t) < 1 ∧
      |t - (1+radiusRatio p q)/2| < ε ∧
      ∃ H : ℕ, ∃ hH : 3 ≤ H, ∀ h : ℕ, ∀ hh : H ≤ h, 12*conductor p q ∣ h →
        ∃ L B : ℕ, ∀ n : ℕ, ∀ hn : 0 < n, ∀ hd : p*q*h ∣ n,
          let G := layerGraph t (hH.trans hh) hn hd
          Nonempty (G.Routes L) ∧ ∃ f, Solution G (n^B) f := by
  obtain ⟨a,b,ha,ht,hu,hmax,he,hs⟩ := signed_flow p q hr hε
  obtain ⟨H,hH,hA⟩ := uniform_routes p q hc ht hu hmax
  refine ⟨a,b,ha,ht,hu,hmax,he,H,hH,?_⟩
  intro h hh hd
  obtain ⟨L,hL⟩ := hA h hh ((Nat.dvd_mul_right ..).trans hd)
  obtain ⟨B,hB⟩ := hs L
  refine ⟨L,B,?_⟩
  intro n hn hdiv
  let G := layerGraph (stepSize q a b) (hH.trans hh) hn hdiv
  have hm : conductor p q ∣ n :=
    (Nat.dvd_mul_left ..).trans (hd.trans ((Nat.dvd_mul_left ..).trans hdiv))
  obtain ⟨U⟩ := hL G rfl hdiv
  exact ⟨⟨U⟩,hB G rfl hm U⟩

/-- In particular the orders contain every positive multiple of a
fixed positive integer d, with the same scale and polynomial bound. -/
theorem flow_multiples (p q : ℕ) [NeZero p] [NeZero q] (hc : p.Coprime q)
    (hr : radiusRatio p q < 3) {ε : ℝ} (hε : 0 < ε) :
    ∃ t : ℝ, 1 < t ∧ t < radiusRatio p q ∧ |t - (1+radiusRatio p q)/2| < ε ∧
      ∃ d B : ℕ, 0 < d ∧ ∀ k : ℕ, 0 < k →
        ∃ G : Graph (d*k) p q, G.s = (t:ℂ) ∧ ∃ f, Solution G ((d*k)^B) f := by
  obtain ⟨a,b,_,ht,hu,_,he,H,hH,h⟩ := signed_flow_complete p q hc hr hε
  have hp := NeZero.pos p
  have hq := NeZero.pos q
  have hm := conductor_pos p hq
  let h₀ := 12*conductor p q * H
  have hh : H ≤ h₀ := Nat.le_mul_of_pos_left _ (by positivity)
  obtain ⟨_,B,hB⟩ := h h₀ hh (Nat.dvd_mul_right _ _)
  let d := p*q*h₀
  have hd : 0 < d := Nat.mul_pos (Nat.mul_pos hp hq) (lt_of_lt_of_le (by omega) hh)
  refine ⟨_,ht,hu,he,d,B,hd,?_⟩
  intro k hk
  have hn := Nat.mul_pos hd hk
  have hk' : p*q*h₀ ∣ d*k := Nat.dvd_mul_right _ _
  exact ⟨layerGraph _ (hH.trans hh) hn hk',rfl,(hB _ hn hk').2⟩

end Poly.Signed
