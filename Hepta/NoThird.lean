module
public import Hepta.ExceptionalMode

@[expose] public section
noncomputable section
namespace Hepta
open Finset Num Gr

variable {m k : ℕ}

theorem totient_28 (hm : 0 < m) (h3 : ¬3 ∣ m) (h : 28 ∣ m) (ht : m.totient ≤ 24)
    (h' : m.totient < 24 ∨ ¬8 ∣ m) : m = 28 := by
  obtain ⟨t,rfl⟩ := h
  by_cases h₁ : t = 1
  · rw [h₁,mul_one]
  obtain ⟨p,hp,hpt⟩ := Nat.exists_prime_and_dvd h₁
  have hd : p*28 ∣ 28*t := by rw [mul_comm p]; exact Nat.mul_dvd_mul_left 28 hpt
  have hl := Nat.le_of_dvd (Nat.totient_pos.mpr hm) (Nat.totient_dvd_of_dvd hd)
  have h₂ : 2 ≤ p := hp.two_le
  have h₃ : p ≠ 3 := by
    rintro rfl
    exact h3 (dvd_mul_of_dvd_right hpt 28)
  have h₄ : Nat.totient 28 = 12 := by decide
  by_cases hd' : p ∣ 28
  · rw [Nat.totient_mul_of_dvd hd',h₄] at hl
    have he : p = 2 := by omega
    rw [he] at hd
    have h₈ := (show 8 ∣ 2*28 by decide).trans hd
    have := h'.resolve_right (not_not.mpr h₈)
    omega
  · rw [Nat.totient_mul_of_prime_of_not_dvd hp hd',h₄] at hl
    have he : p = 2 := by omega
    exact (hd' (he ▸ (by decide : 2 ∣ 28))).elim

namespace Num
theorem pull_coprime {ι : Type*} {s t : Finset ι} {a : ι → ℂ}
    (hm : 0 < m) (hk : k.Coprime m) (ha : ∀ i, a i ^ m = 1)
    (h : sqSum s (raise a k) = sqSum t (raise a k)) : sqSum s a = sqSum t a := by
  obtain ⟨f,hf,he⟩ := lift_values hm ha
  obtain ⟨σ,hσ⟩ := cyc_aut hm hk
  have hh : sqSum s f = sqSum t f := by
    apply σ.injective
    simp only [sqSum,map_mul,map_sum,map_inv₀,hσ _ (hf _)]
    apply Subtype.ext
    simpa [sqSum,raise,he] using h
  simpa [sqSum,he] using congrArg (fun x : Cyc m => (x:ℂ)) hh

end Num

namespace Diagram
variable {L : Layout 7} {g : Fin 5 → Placement} {b : Bool} (D : Diagram g m)

theorem faithful (hm : 0 < m) (h : D.Sing k) (hk : atOrder m k = m) : D.Sing 1 := by
  have hp : IsPrimitiveRoot (root m ^ k) m := by
    exact (congrArg (IsPrimitiveRoot (root m ^ k)) hk).mp (IsPrimitiveRoot.orderOf _)
  have hc := ((root_primitive hm).pow_iff_coprime hm k).mp hp
  simpa only [Sing,sqSum,raise,pow_one] using pull_coprime hm hc D.val_pow h

theorem no_third [NeZero m] (hg : L.realizes g) (he : ∀ i z, (g i).atPt z = L.f i z)
    (hu : L.turnOrder = m) (h3 : ¬3 ∣ m) (hc : D.Centered)
    (hs : (part g b).card = 3 ∨ (part g b).card = 4) :
    m = 28 ∧ D.Peak b 1 := by
  have hm := NeZero.pos m
  have h₂₈ : 28 ∣ m := by
    have hd := L.turn_dichotomy
    rw [hu] at hd
    exact hd.resolve_left (fun h => h3 ((show 3 ∣ 21 by decide).trans h))
  obtain ⟨k,hk,ho⟩ := D.choice hm hg
  have hp := D.peak hm hg he h3 hc hs hk ho
  have hd (j) : ¬D.Double j := fun h => h3 (D.double_third hp.size h)
  have hl := D.four_modes hg ((show 7 ∣ 28 by decide).trans h₂₈)
  have h₁ (j : Fin m) (hj : D.Sing j.val) (ho' : variation L ≠ 0 → Odd j.val) :
      j ∈ modes m 28 :=
    mem_modes.mpr (D.peak_order hm he hu (D.peak hm hg he h3 hc hs hj ho'))
  have hl' : (modes m 28).card ≤ 12 := (modes_le hm (by decide : 0 < 28)).trans (by decide)
  have heq : m = 28 := by
    by_cases hov : variation L = 0
    · have h := (D.upper_simple _ (fun j hj => h₁ j hj (fun e => (e hov).elim)) hd).trans hl'
      exact totient_28 hm h3 h₂₈ (by omega) (.inl (by omega))
    have hs' (j : Fin m) (hj : D.Sing j.val) : j ∈ modes m 28 ∪ modes m 5 := by
      rcases Nat.even_or_odd j.val with hj'|hj'
      · exact mem_union.mpr (.inr (mem_modes.mpr (D.even_mode hm he hu h3 hp (ho hov) hj' hj)))
      · exact mem_union.mpr (.inl (h₁ j hj (fun _ => hj')))
    have h := (D.upper_simple _ hs' hd).trans (card_union_le ..)
    have hl'' : (modes m 5).card ≤ 4 := (modes_le hm (by decide : 0 < 5)).trans (by decide)
    obtain ⟨q,hq,ho',_⟩ := D.odd_peak hm he hu hp (ho hov)
    apply totient_28 hm h3 h₂₈ (by omega)
    right
    rw [Nat.odd_iff] at ho'
    omega
  exact ⟨heq,D.peak hm hg he h3 hc hs (D.faithful hm hk ((D.peak_order hm he hu hp).trans heq.symm))
    (fun _ => by decide)⟩

end Diagram

theorem Layout.order_or_28 (L : Layout 7) : 21 ∣ L.turnOrder ∨ L.turnOrder = 28 := by
  by_cases h3 : 3 ∣ L.turnOrder
  · exact .inl ((show Nat.Coprime 3 7 by decide).mul_dvd_of_dvd_of_dvd h3 L.seven_dvd_order)
  let : NeZero L.turnOrder := ⟨L.order_pos.ne'⟩
  obtain ⟨g,hg,he⟩ := L.exact_form
  obtain ⟨D,hc⟩ := Diagram.centered_of hg ((Layout.period_iff he).mp L.period_order)
  obtain ⟨_,hs⟩ := larger hg
  exact .inr (D.no_third hg he rfl h3 hc hs).1

end Hepta

