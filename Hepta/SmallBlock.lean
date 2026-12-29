module
public import Hepta.Periods

@[expose] public section
noncomputable section
namespace Hepta
open Finset Function
namespace Gr
variable {g : Fin 5 → Placement}

theorem part_card (g : Fin 5 → Placement) (b : Bool) :
    (part g b).card + (part g (!b)).card = 5 := by
  have h : (part g false).card + (part g true).card = 5 := by
    rw [← compl_part,card_add_card_compl,Fintype.card_fin]
  cases b
  · exact h
  · exact (Nat.add_comm ..).trans h

theorem part_pos {L : Layout 7} (hg : L.realizes g) (b : Bool) : 0 < (part g b).card := by
  obtain ⟨⟨i,hi⟩,⟨j,hj⟩⟩ := L.both_signs hg
  cases b
  · exact card_pos.mpr ⟨_,mem_part.mpr hi⟩
  · exact card_pos.mpr ⟨_,mem_part.mpr hj⟩

theorem larger {L : Layout 7} (hg : L.realizes g) :
    ∃ b, (part g b).card = 3 ∨ (part g b).card = 4 := by
  have hc := part_card g false
  have h₀ := part_pos hg false
  have h₁ := part_pos hg true
  change (part g false).card + (part g true).card = 5 at hc
  by_cases h : 3 ≤ (part g false).card
  · exact ⟨false,by omega⟩
  · exact ⟨true,by omega⟩
end Gr

namespace Diagram
open Num Gr
variable {L : Layout 7} {g : Fin 5 → Placement} {m k : ℕ} {b : Bool} (D : Diagram g m)

theorem not_one (hm : 0 < m) (h : D.Sing k) : atOrder m k ≠ 1 := by
  intro he
  have h₁ (i) : raise D.values k i = 1 := by
    have h' := D.at_pow hm k i
    rwa [he,pow_one] at h'
  have hc := part_card g false
  change (part g false).card + (part g true).card = 5 at hc
  simp only [Sing,sqSum,h₁,inv_one,sum_const,nsmul_eq_mul,mul_one] at h
  have hu : (part g false).card * (part g false).card =
      (part g true).card * (part g true).card := by exact_mod_cast h
  have hh : (part g false).card = (part g true).card := by
    nlinarith
  omega

theorem sum_zero (h : D.Double k) (b : Bool) : D.sumAt k b = 0 := by
  cases b
  · exact h.1
  · exact h.2

theorem double_third (hs : (part g b).card = 3) (h : D.Double k) : 3 ∣ m := by
  have he := D.sum_zero h b
  obtain ⟨i,j,u,hij,hiu,hju,hp⟩ := card_eq_three.mp hs
  simp [sumAt,hp,hij,hiu,hju,values,← Circle.coe_pow,← add_assoc] at he
  apply triangle_three he
  rw [pow_right_comm (D.coeff i).val, pow_right_comm (D.coeff j).val,
    Cycle.powers,Cycle.powers]

theorem double_even (hs : (part g b).card = 2) (h : D.Double k) : ¬ Odd m := by
  intro ho
  have he := D.sum_zero h b
  obtain ⟨i,j,hij,hp⟩ := card_eq_two.mp hs
  simp [sumAt,hp,hij] at he
  have hu := congrArg (fun z : ℂ => z^m) (eq_neg_of_add_eq_zero_left he)
  simp only [ho.neg_pow,pow_right_comm (D.values i) k m,pow_right_comm (D.values j) k m,
    val_pow,one_pow] at hu
  norm_num at hu

theorem no_double_four (hs : (part g b).card = 4) (k) : ¬D.Double k := by
  intro h
  have ht : (part g (!b)).card = 1 := by have := part_card g b; omega
  obtain ⟨j,hj⟩ := card_eq_one.mp ht
  have he := D.sum_zero h (!b)
  rw [sumAt,hj,sum_singleton] at he
  exact pow_ne_zero _ (Circle.coe_ne_zero _) he

theorem five_order (hm : 0 < m) (he : ∀ i z, (g i).atPt z = L.f i z) (hu : L.turnOrder = m)
    (hs : (part g b).card = 3) (ho : Odd m) (h : D.Sing k) : atOrder m k = 5 := by
  have ht : (part g (!b)).card = 2 := by have := part_card g b; omega
  have hf (i) : raise D.values k i ^ m = 1 := by rw [raise,pow_right_comm,D.val_pow,one_pow]
  obtain ⟨h₁,h₂⟩ := odd_five hs ht ho hf ((D.sing_at (b := b)).mp h)
  exact ((Nat.dvd_prime (by decide : Nat.Prime 5)).mp
    (D.order_dvd hm he hu (same_both h₁ h₂))).resolve_left (D.not_one hm h)

include D in
theorem odd_not_three [NeZero m] (hg : L.realizes g) (he : ∀ i z, (g i).atPt z = L.f i z)
    (hu : L.turnOrder = m) (ho : Odd m) (hs : (part g b).card = 3) : False := by
  have hm := NeZero.pos m
  have ht : (part g (!b)).card = 2 := by have := part_card g b; omega
  have h' := D.upper_simple (modes m 5) (fun j hj =>
    mem_modes.mpr (D.five_order hm he hu hs ho hj)) (fun k hk => D.double_even ht hk ho)
  have h₂₁ : 21 ∣ m := by
    rw [← hu] at ho ⊢
    rcases L.turn_dichotomy with h|h
    · exact h
    exact (Nat.not_even_iff_odd.mpr ho (even_iff_two_dvd.mpr ((show 2 ∣ 28 by decide).trans h))).elim
  have hl := Nat.le_of_dvd (Nat.totient_pos.mpr hm) (Nat.totient_dvd_of_dvd h₂₁)
  have h0 := D.four_modes hg ((show 7 ∣ 21 by decide).trans h₂₁)
  have h1 := h'.trans (modes_le hm (show 0 < 5 by decide))
  rw [show Nat.totient 21 = 12 by decide] at hl
  rw [show Nat.totient 5 = 4 by decide] at h1
  omega

end Diagram

theorem Layout.odd_four {L : Layout 7} {g : Fin 5 → Placement} (hg : L.realizes g)
    (he : ∀ i z, (g i).atPt z = L.f i z) (ho : Odd L.turnOrder) :
    ∃ b, (Gr.part g b).card = 4 := by
  let : NeZero L.turnOrder := ⟨L.order_pos.ne'⟩
  obtain ⟨D⟩ := Diagram.exists_of L hg ((Layout.period_iff he).mp L.period_order)
  obtain ⟨b,hb⟩ := Gr.larger hg
  exact ⟨b,hb.resolve_left (fun h => D.odd_not_three hg he rfl ho h)⟩

end Hepta

