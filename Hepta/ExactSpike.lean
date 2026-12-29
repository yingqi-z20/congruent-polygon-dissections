module
public import Hepta.Spike
public import Hepta.Flanking

@[expose] public section
noncomputable section
namespace Hepta.Diagram
open Complex Jet
open scoped ComplexConjugate

open Gr Num Finset
variable {L : Layout 7} {g : Fin 5 → Placement} {m k n j : ℕ} (D : Diagram g m) {b : Bool}

theorem same_divisor (hm : 0 < m) (h : atOrder m k ∣ n) (s : Finset (Fin 5)) :
    SamePower s (raise D.values k) n := by
  have h₁ (i) : (D.values i^k)^n = 1 :=
    orderOf_dvd_iff_pow_eq_one.mp ((orderOf_dvd_iff_pow_eq_one.mpr (D.at_pow hm k i)).trans h)
  exact fun i _ j _ => (h₁ i).trans (h₁ j).symm

theorem exact_spike (hg : L.realizes g) (he : ∀ i z, (g i).atPt z = L.f i z)
    (hu : L.turnOrder = m) (hb : (part g b).card=3 ∨ (part g b).card=4)
    (h : D.Sing k) (hn : ¬ D.Sing (7*k)) :
    (atOrder m k = 42 ∧ ¬SamePower (part g b) (raise D.values k) 21) ∨
    (atOrder m k = 28 ∧ SamePower (part g b) (raise D.values k) 7) := by
  have hm : 0 < m := hu ▸ L.order_pos
  have h14 : ¬atOrder m k ∣ 14 := by
    intro hd
    apply no_fourteen (f:=raise D.values k) (part_card g false)
      (card_pos.mp (part_pos hg _)) (card_pos.mp (part_pos hg _)) _ h
    intro i
    exact orderOf_dvd_iff_pow_eq_one.mp ((orderOf_dvd_iff_pow_eq_one.mpr (D.at_pow hm k i)).trans hd)
  have h₆ : ¬ atOrder m k ∣ 6 := by
    intro hd
    apply hn
    have e : raise D.values (7*k) = raise D.values k := by
      funext i
      have hi := orderOf_dvd_iff_pow_eq_one.mp
        ((orderOf_dvd_iff_pow_eq_one.mpr (D.at_pow hm k i)).trans hd)
      rw [raise,raise,Nat.mul_comm,pow_mul,pow_succ,hi,one_mul]
    rwa [Sing,e]
  have h₄ : ¬ atOrder m k ∣ 4 := by
    intro hd
    apply hn
    apply D.sing_opposite _ h
    rw [show k+7*k=k*8 by omega]
    exact (at_dvd hm).mp (hd.trans (by decide))
  rcases (D.spike hb he hu h).resolve_left hn with ⟨_,hsp⟩
  rcases hsp with ⟨hd,_,ht⟩|⟨hd,hw,_⟩
  · have htt : ¬atOrder m k ∣ 21 := fun d => ht (D.same_divisor hm d _)
    have hx : ∀ i : Fin 43, i.val ∣ 42 → ¬i.val ∣ 14 → ¬i.val ∣ 6 → ¬i.val ∣ 21 →
        i.val=42 := by decide +kernel
    exact .inl ⟨hx ⟨_,Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) hd)⟩ hd h14 h₆ htt,ht⟩
  have hx : ∀ i : Fin 29, i.val ∣ 28 → ¬i.val ∣ 14 → ¬i.val ∣ 4 → i.val=28 := by decide +kernel
  exact .inr ⟨hx ⟨_,Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) hd)⟩ hd h14 h₄,hw⟩

end Hepta.Diagram

