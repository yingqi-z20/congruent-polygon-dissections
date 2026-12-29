module
public import Hepta.AlignPhase
public import Hepta.UniqueSpike

@[expose] public section
noncomputable section
namespace Hepta.Mirror.Frame
open Complex Jet
open scoped ComplexConjugate

open Gr Finset
variable (F : Frame) {j k : ℕ}

theorem spikes :
    ∃ n, (n=42 ∨ n=28) ∧ ∀ j, F.D.Sing j → F.D.Sing (7*j) ∨ atOrder F.m j=n :=
  F.D.unique_spike F.realizes F.fit rfl

theorem floor : 16 ≤ nullity (F.D.angular ℂ) := by
  have hd := F.D.four_modes F.realizes F.L.seven_dvd_order
  have ht : 24 ≤ F.m.totient := by
    by_contra! h
    have := small21 F.mpos h F.dvd21
    have := F.large
    omega
  omega

theorem flank (hs : F.D.Sing j) (h : 7 ∣ j) (ha : ¬F.D.agrees j) :
    ∃ l, Odd l ∧ j = l+1 ∧ F.D.Sing l ∧ F.D.Sing (l+2) := by
  obtain ⟨he,l,rfl,h₁,h₂⟩ := F.D.flanking F.mpos (fun _ => rfl) F.realizes hs h ha
  exact ⟨l,by rw [Nat.even_iff] at he;rw [Nat.odd_iff];omega,rfl,h₁,h₂⟩

theorem flank_gcd {l d n : ℕ} (ho : Odd l) (hl : d ∣ l*n) (hr : d ∣ (l+2)*n) :
    d ∣ n := by
  have hw := Nat.dvd_gcd hl hr
  have hc : Nat.Coprime l (l+2) := Nat.coprime_self_add_right.mpr (Nat.coprime_two_right.mpr ho)
  rwa [Nat.gcd_mul_right,hc.gcd_eq_one,one_mul] at hw

theorem match_odd (hs : F.D.Sing (7*j)) (ho : Odd j) : F.D.agrees (7*j) :=
  F.D.odd_match (fun _ => rfl) F.realizes hs (dvd_mul_right ..) ((by decide : Odd 7).mul ho)

/-- No cutoff on m is needed. Even after deleting all exceptional frequencies,
the remaining modes force an equilateral signed triple. -/
theorem force_triangle : ∃ j, F.D.agrees j := by
  by_contra! hn
  obtain ⟨n,hc,ht⟩ := F.spikes
  have ho (l) (hl : F.D.Sing l) (ho : Odd l) : F.m ∣ l*n := by
    apply (at_dvd F.mpos).mp
    exact dvd_of_eq ((ht _ hl).resolve_left fun e => hn _ (F.match_odd e ho))
  have hs (j) (hj : F.D.Sing j) : atOrder F.m j = n := by
    refine (ht _ hj).resolve_left fun he => ?_
    obtain ⟨l,hl,_,h₁,h₂⟩ := F.flank he (dvd_mul_right ..) (hn _)
    have hd := flank_gcd hl (ho l h₁ hl) (ho _ h₂ (hl.add_even (by decide)))
    have := Nat.le_of_dvd (show 0<n by omega) hd
    have := F.large
    omega
  have hd (k) : ¬F.D.Double k := by
    rintro ⟨a,b⟩
    apply hn k
    rw [Diagram.agrees,a,b,map_zero]
  have hu := (F.D.upper_simple (modes F.m n) (fun j hj => mem_modes.mpr (hs j.val hj)) hd).trans
    (modes_le F.mpos (show 0<n by omega))
  have hx := F.floor.trans hu
  rcases hc with rfl|rfl <;> revert hx <;> decide

end Hepta.Mirror.Frame

