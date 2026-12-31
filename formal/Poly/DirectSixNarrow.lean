/- The prime-extension argument adapts
   ../../heptagon5/formal/Hepta/RotationOrder.lean.
   See ../../heptagon5/formal/NOTICE and ../../heptagon5/formal/LICENSE. -/
module

public import Poly.DirectSixEndpoints

@[expose] public section

/-! The simultaneous height estimate leaves only (n,m) = (5,30) or (5,60). -/

noncomputable section
namespace Poly.DirectSix
open Hepta

variable {d n m : ℕ}

private theorem two_blocks (hn : 0<n) (h3 : ¬3∣n) (hm : 0<m) (h30 : 30∣m) :
    2 ≤ blocks n m := by
  have hd : 3 * n ∣ n.lcm m :=
    ((Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 3)).mpr h3).mul_dvd_of_dvd_of_dvd
      (((by decide : 3∣30).trans h30).trans (Nat.dvd_lcm_right n m)) (Nat.dvd_lcm_left n m)
  have ht := Nat.le_of_dvd (Nat.totient_pos.mpr (Nat.lcm_pos hn hm)) (Nat.totient_dvd_of_dvd hd)
  rw [Nat.totient_mul_of_prime_of_not_dvd (by decide) h3] at ht
  exact (Nat.le_div_iff_mul_le (Nat.totient_pos.mpr hn)).mpr ht

private theorem larger_order (hm : 0<m) (hd : d ∣ m) (he : m ≠ d) :
    ∃ p : ℕ, p.Prime ∧ p*d ∣ m ∧ (p*d).totient ≤ m.totient := by
  obtain ⟨t,ht⟩ := hd
  obtain ⟨p,hp,hpt⟩ := Nat.exists_prime_and_dvd (show t ≠ 1 by
    intro hu
    rw [hu,mul_one] at ht
    exact he ht)
  have hd : p*d ∣ m := by rw [ht,mul_comm p]; exact Nat.mul_dvd_mul_left _ hpt
  exact ⟨p,hp,hd,Nat.le_of_dvd (Nat.totient_pos.mpr hm) (Nat.totient_dvd_of_dvd hd)⟩

private theorem odd_five (hn : 0<n) (ho : Odd n) (h5 : 5∣n) (ht : n.totient ≤ 6) : n = 5 := by
  by_contra he
  obtain ⟨p,hp,hd,hl⟩ := larger_order hn h5 he
  have h2 := hp.two_le
  have h3 : p ≠ 2 := by
    rintro rfl
    exact ho.not_two_dvd_nat ((dvd_mul_right ..).trans hd)
  by_cases h : p ∣ 5
  · rw [Nat.totient_mul_of_dvd h,show Nat.totient 5 = 4 by decide] at hl
    omega
  rw [Nat.totient_mul_of_prime_of_not_dvd hp h,show Nat.totient 5 = 4 by decide] at hl
  omega

private theorem small_order (hm : 0<m) (h30 : 30∣m) (ht : m.totient ≤ 16) :
    m = 30 ∨ m = 60 := by
  by_cases h : m = 30
  · exact .inl h
  obtain ⟨p,hp,hd,hl⟩ := larger_order hm h30 h
  have h2 := hp.two_le
  have hp2 : p = 2 := by
    by_cases h' : p ∣ 30
    · rw [Nat.totient_mul_of_dvd h',show Nat.totient 30 = 8 by decide] at hl
      omega
    rw [Nat.totient_mul_of_prime_of_not_dvd hp h',show Nat.totient 30 = 8 by decide] at hl
    have : p ≠ 3 := by rintro rfl; exact h' (by decide)
    omega
  subst p
  right
  by_contra he
  obtain ⟨q,hq,_,hq'⟩ := larger_order hm (show 60 ∣ m from hd) he
  have hq2 := hq.two_le
  by_cases h' : q ∣ 60
  · rw [Nat.totient_mul_of_dvd h',show Nat.totient 60 = 16 by decide] at hq'
    omega
  rw [Nat.totient_mul_of_prime_of_not_dvd hq h',show Nat.totient 60 = 16 by decide] at hq'
  have : q ≠ 2 := by rintro rfl; exact h' (by decide)
  omega

theorem narrow (hn : 5≤n) (ho : Odd n) (h3 : ¬3∣n) (h5 : 5∣n) (hm : 0<m) (h30 : 30∣m)
    (k : ℕ) (hl : m ≤ 8 + k) (hu : k + (n.totient-1) * blocks n m ≤ m + blocks n m) :
    n = 5 ∧ ((m = 30 ∧ k ≤ 26) ∨ (m = 60 ∧ k ≤ 52)) := by
  have hn' : 0<n := by omega
  have hb := two_blocks hn' h3 hm h30
  have h4 : 4 ≤ n.totient :=
    Nat.le_of_dvd (Nat.totient_pos.mpr hn') (Nat.totient_dvd_of_dvd h5)
  have h' : (n.totient-2) * blocks n m ≤ 8 := by
    rw [Nat.sub_mul,Nat.one_mul] at hu
    rw [Nat.sub_mul]
    omega
  have h6 := (Nat.mul_le_mul_left (n.totient-2) hb).trans h'
  have he := odd_five hn' ho h5 (by omega)
  subst n
  refine ⟨rfl,?_⟩
  have hd : 5∣m := (by decide : 5∣30).trans h30
  have hB : blocks 5 m * 4 = m.totient := by
    rw [blocks,Nat.lcm_eq_right hd,← show Nat.totient 5 = 4 by decide]
    exact Nat.div_mul_cancel (Nat.totient_dvd_of_dvd hd)
  rw [show Nat.totient 5 = 4 by decide] at hu
  rcases small_order hm h30 (by omega) with rfl|rfl
  · rw [show Nat.totient 30 = 8 by decide] at hB
    exact .inl ⟨rfl,by omega⟩
  rw [show Nat.totient 60 = 16 by decide] at hB
  exact .inr ⟨rfl,by omega⟩

end Poly.DirectSix
