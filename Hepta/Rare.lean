module
public import Hepta.TrimOrder

@[expose] public section
noncomputable section
namespace Hepta.Mirror.Frame
open Complex Jet
open scoped ComplexConjugate

open Gr Finset
variable (F : Frame) {j k : ℕ}

/-- The order of a singular character that is not explained by a triangle. -/
theorem rare (hs : F.D.Sing j) (ha : ¬F.D.agrees j) :
    atOrder F.m j = 21 ∨ atOrder F.m j = 28 ∨ atOrder F.m j = 42 := by
  obtain ⟨b,hb⟩ := larger F.realizes
  by_cases hk : F.D.Sing (7*j)
  · have hd := F.agrees_seven hk (dvd_mul_right ..)
    have hl := (at_dvd F.mpos).mpr (F.order42_of_seven hs ha hd)
    have hm : ¬ atOrder F.m j ∣ 6 := by
      intro he
      have ht := F.period_iff.mp ((at_dvd F.mpos).mp he)
      apply ha
      have e (b) : F.component (7*j) b = F.component j b := by
        rw [component,component]
        refine sum_congr rfl fun i _ => ?_
        rw [show 7*j=j+j*6 by omega,pow_add,← Circle.coe_pow (F.u i) (j*6),ht,Circle.coe_one,mul_one]
      apply F.eq_parts.mpr
      rwa [F.eq_parts,e,e] at hd
    have h₀ : ¬atOrder F.m j ∣ 14 := by
      intro he
      apply Num.no_fourteen (f:=Num.raise F.D.values j) (part_card F.g false)
        (card_pos.mp (part_pos F.realizes _)) (card_pos.mp (part_pos F.realizes _)) _ hs
      intro i
      exact orderOf_dvd_iff_pow_eq_one.mp
        ((orderOf_dvd_iff_pow_eq_one.mpr (F.D.at_pow F.mpos j i)).trans he)
    have e : ∀ n : Fin 43, n.val ∣ 42 → ¬n.val ∣ 6 → ¬n.val ∣ 14 →
        n.val=21 ∨ n.val=28 ∨ n.val=42 := by decide +kernel
    exact e ⟨_,Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) hl)⟩ hl hm h₀
  rcases F.D.exact_spike F.realizes F.fit rfl hb hs hk with ⟨h,_⟩|⟨h,_⟩ <;> omega

theorem rare_ratio (hs : F.D.Sing j) (ha : ¬F.D.agrees j) : ¬F.h ∣ j*12 := by
  intro hd
  have he := F.rare hs ha
  have ht := F.order84 hs ha
  have hx := F.orbit hs ha hd ((by decide : Nat.Coprime 13 84).coprime_dvd_right ht)
    (by decide) (by rcases he with h|h|h <;> rw [h] <;> decide)
  have hy := F.orbit hs ha hd ((by decide : Nat.Coprime 25 84).coprime_dvd_right ht)
    (by decide) (by rcases he with h|h|h <;> rw [h] <;> decide)
  have he' : 13 ≡ 25 [MOD atOrder F.m j] := by
    apply F.same_index
    intro i
    apply Circle.ext
    simp only [Circle.coe_pow]
    exact (hx i).trans (hy i).symm
  rcases he with h|h|h <;> rw [h] at he' <;> revert he' <;> decide

theorem rare_seven (hs : F.D.Sing j) (ha : ¬F.D.agrees j) : 7 ∣ F.h := by
  have ht := F.hm.trans ((at_dvd F.mpos).mp (F.order84 hs ha))
  rw [show j*84=7*(j*12) by omega] at ht
  by_contra hn
  exact F.rare_ratio hs ha (((Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 7)).mpr hn).symm.dvd_of_dvd_mul_left ht)

end Hepta.Mirror.Frame

