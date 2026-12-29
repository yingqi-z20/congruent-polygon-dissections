module
public import Hepta.ForceTriangle

@[expose] public section
noncomputable section
namespace Hepta.IndexBound
open Complex Jet
open scoped ComplexConjugate

variable {n d : ℕ}

theorem step (hn : 0 < n) (hu : n.totient ≤ 24) (hd : d ∣ n) (hp : 42 ∣ d)
    (hl : 12 ≤ d.totient) (he : n ≠ d) : 2*d ∣ n ∧ d.totient ≤ 12 := by
  obtain ⟨t,ht⟩ := hd
  obtain ⟨p,hp',hpt⟩ := Nat.exists_prime_and_dvd (show t ≠ 1 by
    intro hw
    rw [hw,mul_one] at ht
    exact he ht)
  have hd : p*d ∣ n := by rw [ht,mul_comm p]; exact Nat.mul_dvd_mul_left _ hpt
  have h := (Nat.le_of_dvd (Nat.totient_pos.mpr hn) (Nat.totient_dvd_of_dvd hd)).trans hu
  have h₂ := hp'.two_le
  by_cases h' : p ∣ d
  · rw [Nat.totient_mul_of_dvd h'] at h
    have h₃ : p=2 := by nlinarith
    subst p
    exact ⟨hd,by omega⟩
  rw [Nat.totient_mul_of_prime_of_not_dvd hp' h'] at h
  have h₃ : p≤3 := by have := (Nat.mul_le_mul_left (p-1) hl).trans h; omega
  have h₄ : p ∣ 42 := by interval_cases p <;> decide
  exact (h' (h₄.trans hp)).elim

theorem small (hn : 0 < n) (hd : 42 ∣ n) (hu : n.totient ≤ 24) : n ∣ 84 := by
  by_cases he : n=42
  · rw [he];decide
  have h : 84 ∣ n := (step hn hu hd dvd_rfl (by decide) he).1
  by_cases e : n=84
  · exact dvd_of_eq e
  exact ((by decide : ¬Nat.totient 84 ≤ 12) (step hn hu h (by decide) (by decide) e).2).elim

theorem two (hn : 0 < n) (hd : 42 ∣ n)
    (h : ∀ x y : ℕ, x.Coprime n → y.Coprime n → x ≡ 1 [MOD 42] → y ≡ 1 [MOD 42] →
      x ≡ 1 [MOD n] ∨ y ≡ 1 [MOD n] ∨ x ≡ y [MOD n]) :
    n ∣ 84 := by
  classical
  let : NeZero n := ⟨hn.ne'⟩
  let f : (ZMod n)ˣ →* (ZMod 42)ˣ := Units.map (ZMod.castHom hd (ZMod 42))
  let idx (x : f.ker) : ℕ := (x.val : ZMod n).val
  have hidx (x : f.ker) : idx x ≡ 1 [MOD 42] := by
    unfold idx
    rw [← ZMod.natCast_eq_natCast_iff,Nat.cast_one,ZMod.natCast_val]
    exact congrArg Units.val (MonoidHom.mem_ker.mp x.property)
  have hx (x y : f.ker) (e : idx x ≡ idx y [MOD n]) : x=y := by
    apply Subtype.ext
    apply Units.ext
    simpa only [idx,ZMod.natCast_zmod_val] using (ZMod.natCast_eq_natCast_iff _ _ _).mpr e
  have h₁ (x : f.ker) (e : idx x ≡ 1 [MOD n]) : x = 1 := by
    apply Subtype.ext
    apply Units.ext
    change (x.val : ZMod n) = (1:ZMod n)
    simpa only [idx,ZMod.natCast_zmod_val,Nat.cast_one] using
      (ZMod.natCast_eq_natCast_iff _ _ _).mpr e
  have inj : Function.Injective (fun u : f.ker => decide (u=1)) := by
    intro x y hxy
    rcases h (idx x) (idx y) (ZMod.val_coe_unit_coprime _) (ZMod.val_coe_unit_coprime _)
      (hidx x) (hidx y) with hx'|hy'|e
    · rw [h₁ x hx'] at hxy ⊢
      exact (by simpa using hxy.symm : y=1).symm
    · rw [h₁ y hy'] at hxy ⊢
      simpa using hxy
    exact hx _ _ e
  have hk : Nat.card f.ker ≤ 2 := (Nat.card_le_card_of_injective _ inj).trans (by simp)
  have hr : Nat.card f.range ≤ 12 := f.range.card_le_card_group.trans (by
    rw [Nat.card_eq_fintype_card,ZMod.card_units_eq_totient]; decide)
  apply small hn hd
  rw [← ZMod.card_units_eq_totient,← Nat.card_eq_fintype_card,← Subgroup.card_ker_mul_card_range f]
  exact Nat.mul_le_mul hk hr

end Hepta.IndexBound

