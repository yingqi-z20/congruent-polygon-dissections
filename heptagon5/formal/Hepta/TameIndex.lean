module
public import Hepta.ForceTriangle

@[expose] public section
noncomputable section
namespace Hepta.Mirror.Frame
open Complex Jet
open scoped ComplexConjugate

open Gr Finset
variable (F : Frame) {j k : ℕ}

theorem coprime_odd {l} (ho : Odd l) : Nat.Coprime 2 l :=
  Nat.coprime_two_left.mpr ho

theorem odd_tame {n}
    (e : ∀ j, F.D.Sing j → F.D.Sing (7*j) ∨ atOrder F.m j=n)
    (hs : F.D.Sing j) (ho : Odd j) :
    F.h ∣ j*42 ∨ F.m ∣ j*n := by
  rcases e _ hs with he|he
  · left
    have ht := F.six (F.match_odd he ho)
    rwa [show 7*j*6=j*42 by omega] at ht
  exact .inr ((at_dvd F.mpos).mp (dvd_of_eq he))

theorem small_flank_pair {l} (hl : Odd l) (h₁ : F.D.Sing l) (h₂ : F.D.Sing (l+2)) :
    F.h ∣ 42 := by
  have hr : Odd (l+2) := hl.add_even (by decide)
  obtain ⟨n,hn,e⟩ := F.spikes
  have h₃ := F.odd_tame e h₁ hl
  have h₄ := F.odd_tame e h₂ hr
  have h84 {i} (h : F.h ∣ i*42 ∨ F.m ∣ i*n) : F.h ∣ i*84 := by
    rcases h with h|h
    · exact h.trans (Nat.mul_dvd_mul_left _ (by decide))
    exact F.hm.trans (h.trans (Nat.mul_dvd_mul_left _ (by rcases hn with rfl|rfl <;> decide)))
  have h := flank_gcd hl (h84 h₃) (h84 h₄)
  have reduce {i} (hi : Odd i) (ht : F.h ∣ i*42) : F.h ∣ 42 := by
    have hh : F.h ∣ 2*42 := h
    have hw := Nat.dvd_gcd hh ht
    rwa [Nat.gcd_mul_right,(coprime_odd hi).gcd_eq_one,one_mul] at hw
  rcases h₃ with d|d
  · exact reduce hl d
  rcases h₄ with w|w
  · exact reduce hr w
  have hh := Nat.le_of_dvd (show 0<n by omega) (flank_gcd hl d w)
  have := F.large
  omega

theorem even_small (hs : F.D.Sing j) (hd : 7 ∣ j) (ha : ¬F.D.agrees j) :
    F.h ∣ 42 := by
  obtain ⟨l,hl,_,h₁,h₂⟩ := F.flank hs hd ha
  exact F.small_flank_pair hl h₁ h₂

theorem tame (hs : F.D.Sing j) : F.h ∣ j*42 ∨ F.m ∣ j*28 := by
  rcases F.D.promote F.realizes F.fit rfl hs with h|h|h
  · left
    by_cases a : F.D.agrees (7*j)
    · have ht := F.six a
      rwa [show 7*j*6=j*42 by omega] at ht
    exact (F.even_small h (dvd_mul_right ..) a).trans (dvd_mul_left ..)
  · exact .inl (F.hm.trans ((at_dvd F.mpos).mp h))
  exact .inr ((at_dvd F.mpos).mp h)

end Hepta.Mirror.Frame

