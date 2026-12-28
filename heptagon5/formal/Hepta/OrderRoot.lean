module
public import Hepta.TwinMode

@[expose] public section
noncomputable section
namespace Hepta.Diagram
open Num Gr Finset

variable {L : Layout 7} {g : Fin 5 → Placement} {m k d q : ℕ} (D : Diagram g m)

/-- A singular frequency gives the canonical frequency of the same order. -/
theorem canon (hm : 0 < m) (h : D.Sing k) (he : m = q * atOrder m k) :
    D.Sing q := by
  have hd := at_pos hm k
  have ht : m ∣ k * atOrder m k := (at_dvd hm).mp (dvd_refl _)
  have hq : q ∣ k := (Nat.mul_dvd_mul_iff_right hd).mp (by rw [← he]; exact ht)
  obtain ⟨r,hr⟩ := hq
  have hp := (root_primitive hm).pow hm he
  have hpow : IsPrimitiveRoot (root m^k) (atOrder m k) := IsPrimitiveRoot.orderOf _
  have hc : r.Coprime (atOrder m k) := (hp.pow_iff_coprime hd r).mp (by
    rw [← pow_mul,← hr]; exact hpow)
  apply pull_coprime (a:=raise D.values q) hd hc
  · intro i
    rw [raise,← pow_mul,← he,D.val_pow]
  simpa only [Sing,sqSum,raise,← pow_mul,← hr] using h

theorem canon_div (hm : 0 < m) (h : D.Sing k) (he : m = q*d) (hd : atOrder m k ∣ d) :
    D.Sing (q*(d / atOrder m k)) :=
  D.canon hm h (by rw [mul_assoc,Nat.div_mul_cancel hd]; exact he)

theorem twin_cases (hg : L.realizes g) (he : ∀ i z, (g i).atPt z = L.f i z)
    (hu : L.turnOrder = m) (ht : Twin g) (h : D.Sing k) :
    let n := atOrder m k
    n = 3 ∨ n = 4 ∨ n = 6 ∨ n = 21 ∨ n = 28 ∨ n = 42 := by
  have hm : 0 < m := hu ▸ L.order_pos
  have hl : ¬atOrder m k ∣ 14 := by
    intro hd
    apply no_fourteen (f:=raise D.values k) (part_card g false)
      (card_pos.mp (part_pos hg _)) (card_pos.mp (part_pos hg _)) _ h
    intro i
    exact orderOf_dvd_iff_pow_eq_one.mp ((orderOf_dvd_iff_pow_eq_one.mpr (D.at_pow hm k i)).trans hd)
  have hn : atOrder m k ≤ 42 := by
    rcases D.twin_order hg he hu ht h with hp|hp
    · exact Nat.le_of_dvd (by decide) hp
    exact (Nat.le_of_dvd (by decide) hp).trans (by decide)
  have hh : ∀ i : Fin 43, (i.val ∣ 42 ∨ i.val ∣ 28) → (¬i.val ∣ 14) →
      i.val = 3 ∨ i.val = 4 ∨ i.val = 6 ∨ i.val = 21 ∨ i.val = 28 ∨ i.val = 42 := by decide +kernel
  exact hh ⟨_,Nat.lt_succ_of_le hn⟩ (D.twin_order hg he hu ht h) hl

end Hepta.Diagram
