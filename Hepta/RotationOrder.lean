module
public import Hepta.FromTwin

/-! Every rotation pair forces a common period 42.
This does not use an a priori cutoff on the order. -/

@[expose] public section
noncomputable section
namespace Hepta
open Gr Num Finset RotBound

variable {g : Fin 5 → Placement} {m q d : ℕ} {L : Layout 7}

theorem small_totient (hm : 0<m) (h : m.totient < 24) (hd : d ∣ m)
    (hs : d.totient = 12) (he : m ≠ d) : 2*d ∣ m ∧ ¬2 ∣ d := by
  obtain ⟨t,ht⟩ := hd
  obtain ⟨p,hp,hpt⟩ := Nat.exists_prime_and_dvd (show t ≠ 1 by
    intro hu
    rw [hu,mul_one] at ht
    exact he ht)
  have hd : p*d ∣ m := by rw [ht,mul_comm p]; exact Nat.mul_dvd_mul_left _ hpt
  have hl := Nat.le_of_dvd (Nat.totient_pos.mpr hm) (Nat.totient_dvd_of_dvd hd)
  have hp' := hp.two_le
  by_cases h' : p ∣ d
  · rw [Nat.totient_mul_of_dvd h',hs] at hl
    omega
  rw [Nat.totient_mul_of_prime_of_not_dvd hp h',hs] at hl
  have hn : p = 2 := by omega
  subst p
  exact ⟨hd,h'⟩

theorem small21 (hm : 0<m) (h : m.totient < 24) (hd : 21 ∣ m) :
    m = 21 ∨ m = 42 := by
  by_cases e : m=21
  · exact .inl e
  have h42 : 42 ∣ m := (small_totient hm h hd (by decide) e).1
  right
  by_contra h'
  exact (small_totient hm h h42 (by decide) h').2 (by decide)

namespace Diagram
variable (D : Diagram g m)

theorem two_collections [NeZero m] (hg : L.realizes g)
    (ho : L.turnOrder = m) (hr : Twin g) {l j : ℕ} (hl : l=21 ∨ l=28 ∨ l=42)
    (hj : j=3 ∨ j=6) (h : ∀ k, D.Sing k → atOrder m k = l ∨ atOrder m k = j) :
    m ∣ 42 := by
  have hm : 0 < m := ho ▸ L.order_pos
  have h₇ : 7 ∣ m := ho ▸ L.seven_dvd_order
  have h₃ : 21 ∣ m := ho ▸ L.twenty_one
  have ha : (modes m l).card ≤ 12 := (modes_le hm (show 0 < l by omega)).trans
    (by rcases hl with rfl|rfl|rfl <;> decide)
  have hb : (modes m j).card ≤ 2 := (modes_le hm (show 0 < j by omega)).trans
    (by rcases hj with rfl|rfl <;> decide)
  have ht := D.upper_simple (modes m l ∪ modes m j)
    (fun k h' => mem_union.mpr ((h _ h').imp mem_modes.mpr mem_modes.mpr)) (D.twin_simple hg hr)
  have hu := ht.trans (card_union_le ..)
  have hv := D.four_modes hg h₇
  rcases small21 hm (by omega) h₃ with rfl|rfl <;> decide

end Diagram

namespace RotBound
variable {b f : Bool} {n : Names g b f} {D : Diagram g m} {z : ℂ} {w : Code}

theorem Scale.order [NeZero m] (s : Scale n D z q w)
    (hg : L.realizes g) (he : ∀ i z, (g i).atPt z = L.f i z)
    (ho : L.turnOrder = m) (hr : Twin g) (hn : n.paired)
    (hm : m=q*d) (hd : d=42 ∨ d=84) (h₄ : 4 ∣ m → d=84) : m ∣ 42 := by
  have hp : 0 < m := ho ▸ L.order_pos
  obtain ⟨l,j,hl,hj,h⟩ := masks (s.approved hn he ho hm hd)
  apply D.two_collections hg ho hr hl hj
  intro k hk
  have hl' := D.twin_cases hg he ho hr hk
  have hdv : atOrder m k ∣ d := by
    have h' := at_period hp k
    have ht : 4 ∣ atOrder m k → d=84 := fun hv => h₄ (hv.trans h')
    rcases hd with rfl|rfl <;>
      rcases hl' with h|h|h|h|h|h <;> rw [h] at ht ⊢ <;> first
      | decide
      | exact False.elim ((by decide : ¬42=84) (ht (by decide)))
  apply h _ hl'
  rw [flag,Bool.and_eq_true,beq_iff_eq,← Nat.dvd_iff_mod_eq_zero]
  exact ⟨hdv,s.detect (D.canon_div hp hk hm hdv)⟩

end RotBound

theorem Twin.turn_dvd (ht : Twin g) (hg : L.realizes g)
    (he : ∀ i z, (g i).atPt z = L.f i z) : L.turnOrder ∣ 42 := by
  let m := L.turnOrder
  have hm : 0 < m := L.order_pos
  let : NeZero m := ⟨hm.ne'⟩
  obtain ⟨D⟩ := Diagram.exists_of L hg ((Layout.period_iff he).mp L.period_order)
  by_cases h₂ : 2 ∣ m
  · have h42 : 42 ∣ m :=
      (by decide : Nat.Coprime 2 21).mul_dvd_of_dvd_of_dvd h₂ L.twenty_one
    obtain ⟨b,f,n,hn⟩ := ht.names hg
    by_cases h₄ : 4 ∣ m
    · have h84 : 84 ∣ m :=
        (by decide : Nat.Coprime 4 21).mul_dvd_of_dvd_of_dvd h₄ L.twenty_one
      obtain ⟨q,hq⟩ := h84
      rw [mul_comm] at hq
      obtain ⟨D',w,s⟩ := scale_exists n D hq (dvd_refl 84)
      exact s.order hg he rfl ht hn hq (.inr rfl) fun _ => rfl
    obtain ⟨q,hq⟩ := h42
    rw [mul_comm] at hq
    obtain ⟨D',w,s⟩ := scale_exists n D hq (by decide)
    exact s.order hg he rfl ht hn hq (.inl rfl) fun h => (h₄ h).elim
  apply D.two_collections hg rfl ht (l:=21) (j:=3) (.inl rfl) (.inl rfl)
  intro k hk
  have hn : ¬2 ∣ atOrder m k := fun h => h₂ (h.trans (at_period hm k))
  have hu := D.twin_cases hg he rfl ht hk
  change atOrder m k = 3 ∨ atOrder m k = 4 ∨ atOrder m k = 6 ∨ atOrder m k = 21 ∨
    atOrder m k = 28 ∨ atOrder m k = 42 at hu
  change atOrder m k = 21 ∨ atOrder m k = 3
  omega

theorem Layout.HasRotation.period42 (hr : L.HasRotation) : L.Period 42 := by
  obtain ⟨g,hg,he⟩ := L.exact_form
  have hd := (hr.twin he).turn_dvd hg he
  obtain ⟨l,hl⟩ := hd
  apply (Layout.period_iff he).mpr
  have hp := (Layout.period_iff he).mp L.period_order
  intro i j h
  rw [hl,pow_mul,pow_mul,hp _ _ h]

end Hepta
