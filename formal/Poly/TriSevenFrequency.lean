module

public import Poly.TriSevenPairing

@[expose] public section

/-! Counting the frequencies left by the four external rotations.
The bound is strict unless a quotient of two orientations has order
eight. No enumeration of the order of the ambient group is needed. -/
noncomputable section
namespace Poly.TriSeven
open Hepta Complex

variable {m j : ℕ} {a b c d : ℂ}

def matching (m : ℕ) (a b c d : ℂ) :=
  (Finset.range m).filter fun j => ¬ 3 ∣ j ∧ a^j+b^j = 0 ∧ c^j+d^j = 0

@[simp] theorem mem_matching :
    j ∈ matching m a b c d ↔ j < m ∧ ¬ 3 ∣ j ∧ a^j+b^j = 0 ∧ c^j+d^j = 0 := by
  simp [matching]

theorem match_left (ha : a ≠ 0) :
    matching m a b c d ⊆ indices m (orderOf (b/a)) := by
  intro j hj
  obtain ⟨ht,h₃,he,_⟩ := mem_matching.mp hj
  exact cancel_index ht h₃ ha he

theorem match_right (hc : c ≠ 0) :
    matching m a b c d ⊆ indices m (orderOf (d/c)) := by
  intro j hj
  obtain ⟨ht,h₃,_,he⟩ := mem_matching.mp hj
  exact cancel_index ht h₃ hc he

theorem match_estimate (hm : 0 < m) (ht : 3 ∣ m) (ha : a^m = 1) (hb : b^m = 1)
    (hc : c^m = 1) (hd : d^m = 1) (hs : a+b+c+d ≠ 0)
    (hq : ¬ (orderOf (b/a) = 4 ∧ orderOf (d/c) = 4)) :
    12*(matching m a b c d).card ≤ m ∧
      (orderOf (b/a) ≠ 8 → orderOf (d/c) ≠ 8 → 12*(matching m a b c d).card < m) := by
  have h₁ := not_zero (unit_of hm ha)
  have h₂ := not_zero (unit_of hm hc)
  by_cases h : orderOf (b/a) ≠ 2 ∧ orderOf (b/a) ≠ 4
  · obtain ⟨hl,he⟩ := small_indices hm ht (ratio_root ha hb) h.1 h.2
    have := Finset.card_le_card (match_left (m := m) (c := c) (d := d) (b := b) h₁)
    omega
  by_cases k : orderOf (d/c) ≠ 2 ∧ orderOf (d/c) ≠ 4
  · obtain ⟨hl,he⟩ := small_indices hm ht (ratio_root hc hd) k.1 k.2
    have := Finset.card_le_card (match_right (m := m) (a := a) (b := b) (d := d) h₂)
    omega
  have hn : ¬ (orderOf (b/a) = 2 ∧ orderOf (d/c) = 2) := by
    intro hh
    apply hs
    rw [ratio_square h₁ hh.1,ratio_square h₂ hh.2]
    ring
  have he : matching m a b c d = ∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro i hi
    have hr := (mem_indices.mp (match_left h₁ hi)).2.2
    have hl := (mem_indices.mp (match_right h₂ hi)).2.2
    rcases (show (orderOf (b/a) = 2 ∧ orderOf (d/c) = 4) ∨
        (orderOf (b/a) = 4 ∧ orderOf (d/c) = 2) from by omega) with ⟨h₃,h₄⟩|⟨h₃,h₄⟩ <;>
      rw [h₃] at hr <;> rw [h₄] at hl <;> omega
  rw [he,Finset.card_empty]
  omega

theorem sums_cover (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1) (hd : ‖d‖ = 1) :
    sums m a b c d ⊆ matching m a b c d ∪ matching m a c b d ∪ matching m a d b c := by
  intro j hj
  obtain ⟨ht,h₃,he⟩ := mem_sums.mp hj
  simp only [Finset.mem_union,mem_matching,ht,h₃,not_false_eq_true,true_and]
  have hh := opposite_pairs (a := a^j) (b := b^j) (c := c^j) (d := d^j)
    (by rw [norm_pow,ha,one_pow]) (by rw [norm_pow,hb,one_pow])
    (by rw [norm_pow,hc,one_pow]) (by rw [norm_pow,hd,one_pow]) he
  exact or_assoc.mpr hh

namespace Single
variable {P : Set ℂ} {Q : Fin 4 → ℂ} (h : Single P Q d m)
include h

theorem frequency_bound : Limit m (frequencies Q m) (∀ i j, orderOf (Q i/Q j) ≠ 8) := by
  have hm := h.positive
  have ht := (root_primitive (by decide : 0 < 3)).dvd_of_pow_eq_one m h.third
  have hs := h.total
  rw [Fin.sum_univ_four] at hs
  have he : frequencies Q m = sums m (Q 0) (Q 1) (Q 2) (Q 3) := by
    ext i
    rw [mem_frequencies,mem_sums,Fin.sum_univ_four]
  rw [he]
  by_cases hp : orderOf (Q 1/Q 0) = 4 ∧ orderOf (Q 3/Q 2) = 4
  · obtain ⟨h₁,h₂⟩ := quarter_limit hm ht (h.roots 0) (h.roots 1) (h.roots 2) (h.roots 3)
      hs hp.1 hp.2
    exact ⟨h₁,fun hn => h₂ ⟨hn _ _,hn _ _⟩⟩
  have hs' : Q 0+Q 2+Q 1+Q 3 ≠ 0 := by rwa [add_right_comm (Q 0)]
  by_cases hq : orderOf (Q 2/Q 0) = 4 ∧ orderOf (Q 3/Q 1) = 4
  · obtain ⟨h₁,h₂⟩ := quarter_limit hm ht (h.roots 0) (h.roots 2) (h.roots 1) (h.roots 3)
      hs' hq.1 hq.2
    have hf : sums m (Q 0) (Q 1) (Q 2) (Q 3) = sums m (Q 0) (Q 2) (Q 1) (Q 3) := by
      ext i
      rw [mem_sums,mem_sums,add_right_comm (Q 0 ^ i)]
    rw [hf]
    exact ⟨h₁,fun hn => h₂ ⟨hn _ _,hn _ _⟩⟩
  have hs'' : Q 0+Q 3+Q 1+Q 2 ≠ 0 := by
    rw [add_right_comm (Q 0),add_right_comm (Q 0+Q 1)]
    exact hs
  by_cases hr : orderOf (Q 3/Q 0) = 4 ∧ orderOf (Q 2/Q 1) = 4
  · obtain ⟨h₁,h₂⟩ := quarter_limit hm ht (h.roots 0) (h.roots 3) (h.roots 1) (h.roots 2)
      hs'' hr.1 hr.2
    have hf : sums m (Q 0) (Q 1) (Q 2) (Q 3) = sums m (Q 0) (Q 3) (Q 1) (Q 2) := by
      ext i
      rw [mem_sums,mem_sums,add_right_comm (Q 0 ^ i) (Q 3 ^ i),
        add_right_comm (Q 0 ^ i+Q 1 ^ i) (Q 3 ^ i)]
    rw [hf]
    exact ⟨h₁,fun hn => h₂ ⟨hn _ _,hn _ _⟩⟩
  obtain ⟨hl,hl'⟩ := match_estimate hm ht (h.roots 0) (h.roots 1) (h.roots 2) (h.roots 3) hs hp
  obtain ⟨hk,_⟩ := match_estimate hm ht (h.roots 0) (h.roots 2) (h.roots 1) (h.roots 3) hs' hq
  obtain ⟨hj,_⟩ := match_estimate hm ht (h.roots 0) (h.roots 3) (h.roots 1) (h.roots 2) hs'' hr
  have hh := (Finset.card_le_card (sums_cover (m := m) (h.unit 0) (h.unit 1) (h.unit 2)
    (h.unit 3))).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_right (Finset.card_union_le _ _) _))
  refine ⟨by omega,fun hn => ?_⟩
  have := hl' (hn _ _) (hn _ _)
  omega

end Single
end Poly.TriSeven
