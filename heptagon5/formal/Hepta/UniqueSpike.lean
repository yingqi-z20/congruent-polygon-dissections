module
public import Hepta.ExactSpike

@[expose] public section
noncomputable section
namespace Hepta.Diagram
open Complex Jet
open scoped ComplexConjugate

open Gr Num Finset
variable {L : Layout 7} {g : Fin 5 → Placement} {m k n j : ℕ} (D : Diagram g m) {b : Bool}

theorem spike_divisor (hm : 0 < m) (hj : atOrder m j = 28) (hk : atOrder m k = 42) :
    Nat.gcd m (j*7) ∣ k*21 := by
  have ht : atOrder m (j*7) = 4 := by
    rw [atOrder,pow_mul,orderOf_pow' _ (by decide),← atOrder,hj]
    decide
  rw [atOrder,orderOf_pow' _ (by
    have hp : j ≠ 0 := by intro e; simp [e,atOrder] at hj
    omega),← (root_primitive hm).eq_orderOf] at ht
  have e : Nat.gcd m (j*7) * 4 = m := by rw [← ht,Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)]
  apply (Nat.mul_dvd_mul_iff_right (by decide : 0<2)).mp
  rw [Nat.mul_assoc k]
  exact (Nat.mul_dvd_mul_left _ (by decide : 2 ∣ 4)).trans (by
    rw [e]
    exact (at_dvd hm).mp (dvd_of_eq hk))

theorem transfer_spike (hm : 0 < m) (hj : atOrder m j = 28) (hk : atOrder m k = 42)
    {s : Finset (Fin 5)} (h : SamePower s (raise D.values j) 7) :
    SamePower s (raise D.values k) 21 := by
  intro a ha b hb
  have he := h a ha b hb
  have hz (u) : D.values u ≠ 0 := Circle.coe_ne_zero _
  rw [raise,raise,← pow_mul,← pow_mul] at he ⊢
  have e : orderOf (D.values a/D.values b) ∣ m := by
    rw [orderOf_dvd_iff_pow_eq_one,div_pow,D.val_pow,D.val_pow,div_one]
  have f : orderOf (D.values a/D.values b) ∣ j*7 := by
    rw [orderOf_dvd_iff_pow_eq_one,div_pow,he,div_self (pow_ne_zero _ (hz _))]
  have w := orderOf_dvd_iff_pow_eq_one.mp ((Nat.dvd_gcd e f).trans (spike_divisor hm hj hk))
  rwa [div_pow,div_eq_one_iff_eq (pow_ne_zero _ (hz _))] at w

/-- Among all singular frequencies in the diagram, at most one exact order
can fail to stay singular upon raising to the seventh power. -/
theorem unique_spike (hg : L.realizes g) (he : ∀ i z, (g i).atPt z = L.f i z)
    (hu : L.turnOrder = m) :
    ∃ n, (n=42 ∨ n=28) ∧ ∀ j, D.Sing j → D.Sing (7*j) ∨ atOrder m j=n := by
  obtain ⟨b,hb⟩ := larger hg
  have hm : 0 < m := hu ▸ L.order_pos
  by_cases hs : ∃ j, D.Sing j ∧ ¬D.Sing (7*j) ∧ atOrder m j=28
  · obtain ⟨j,hj,hn,hj'⟩ := hs
    have hw := (D.exact_spike hg he hu hb hj hn).resolve_left (fun h => by omega)
    refine ⟨28,.inr rfl,fun k hk => or_iff_not_imp_left.mpr fun ht => ?_⟩
    rcases D.exact_spike hg he hu hb hk ht with ⟨hk',hh⟩|⟨hk',_⟩
    · exact (hh (D.transfer_spike hm hj' hk' hw.2)).elim
    exact hk'
  refine ⟨42,.inl rfl,fun k hk => or_iff_not_imp_left.mpr fun ht => ?_⟩
  exact ((D.exact_spike hg he hu hb hk ht).resolve_right fun w => hs ⟨k,hk,ht,w.1⟩).1

end Hepta.Diagram

