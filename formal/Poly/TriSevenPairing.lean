module

public import Poly.TriSevenOrder

@[expose] public section

/-! Vanishing sums of four unit complex numbers and their exceptional
quarter-turn factorizations. -/
noncomputable section
namespace Poly.TriSeven
open Hepta Complex
open scoped ComplexConjugate

variable {m j : ℕ} {a b c d u : ℂ}

theorem opposite_pairs (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1) (hd : ‖d‖ = 1)
    (he : a+b+c+d = 0) :
    (a+b = 0 ∧ c+d = 0) ∨ (a+c = 0 ∧ b+d = 0) ∨ (a+d = 0 ∧ b+c = 0) := by
  by_cases hh : a+b = 0
  · exact Or.inl ⟨hh,by linear_combination he - hh⟩
  have eq (x y : ℂ) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) : x*y*conj (x+y) = x+y := by
    rw [map_add,← inv_eq_conj hx,← inv_eq_conj hy]
    field_simp [not_zero hx,not_zero hy]
    ring
  have h₁ := eq a b ha hb
  have h₂ := eq c d hc hd
  rw [show c+d = -(a+b) by linear_combination he,map_neg,mul_neg,neg_inj] at h₂
  have hp := mul_right_cancel₀ ((map_ne_zero (starRingEnd ℂ)).mpr hh) (h₁.trans h₂.symm)
  have hn : (a+c)*(a+d) = 0 := by linear_combination a*he - hp
  rcases mul_eq_zero.mp hn with h|h
  · exact Or.inr (Or.inl ⟨h,by linear_combination he - h⟩)
  · exact Or.inr (Or.inr ⟨h,by linear_combination he - h⟩)

theorem quarter_square (hu : orderOf u = 4) : u^2 = -1 := by
  have he : (u^2)^2 = 1 := by rw [← pow_mul,show 2*2 = 4 from rfl,← hu,pow_orderOf_eq_one]
  exact (sq_eq_one_iff.mp he).resolve_left fun hh => by
    have hn := orderOf_dvd_of_pow_eq_one hh
    rw [hu] at hn
    omega

def sums (m : ℕ) (a b c d : ℂ) :=
  (Finset.range m).filter fun j => ¬ 3 ∣ j ∧ a^j+b^j+c^j+d^j = 0

@[simp] theorem mem_sums :
    j ∈ sums m a b c d ↔ j < m ∧ ¬ 3 ∣ j ∧ a^j+b^j+c^j+d^j = 0 := by simp [sums]

theorem quarter_product (hb : orderOf (b/a) = 4) (hc : c ≠ 0)
    (hd : orderOf (d/c) = 4) :
    d = (b/a)*c ∨ c = (b/a)*d := by
  have he := (quarter_square hd).trans (quarter_square hb).symm
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with hh|hh
  · exact Or.inl ((div_eq_iff hc).mp hh)
  · right
    rw [(div_eq_iff hc).mp hh,← mul_assoc,mul_neg,← pow_two,quarter_square hb,neg_neg,one_mul]

theorem quarter_cover (ha : a ≠ 0) (hb : orderOf (b/a) = 4) (hd : d = (b/a)*c)
    (hs : a+b+c+d ≠ 0) :
    sums m a b c d ⊆ indices m 4 ∪ indices m (orderOf (c/a)) ∧ orderOf (c/a) ≠ 2 := by
  have hq : b = b/a*a := (div_mul_cancel₀ _ ha).symm
  constructor
  · intro j hj
    obtain ⟨ht,h₃,he⟩ := mem_sums.mp hj
    have hf : (1+(b/a)^j)*(a^j+c^j) = 0 := by
      rw [hd,show b^j = (b/a)^j*a^j by rw [← mul_pow,← hq],mul_pow] at he
      linear_combination he
    rw [Finset.mem_union]
    rcases mul_eq_zero.mp hf with hh|hh
    · left
      rw [← hb]
      apply cancel_index ht h₃ ha
      rw [show b^j = (b/a)^j*a^j by rw [← mul_pow,← hq]]
      linear_combination a^j*hh
    · exact Or.inr (cancel_index ht h₃ ha hh)
  · intro he
    apply hs
    rw [hd,ratio_square ha he,mul_neg,← hq]
    ring

def Limit (m : ℕ) (s : Finset ℕ) (strict : Prop) : Prop :=
  4*s.card ≤ m ∧ (strict → 4*s.card < m)

theorem quarter_bound (hm : 0 < m) (ht : 3 ∣ m) (ha : a^m = 1) (hb : b^m = 1)
    (hc : c^m = 1) (h₄ : orderOf (b/a) = 4) (hd : d = (b/a)*c) (hs : a+b+c+d ≠ 0) :
    Limit m (sums m a b c d) (orderOf (c/a) ≠ 8) := by
  obtain ⟨hl,h₂⟩ := quarter_cover (m := m) (not_zero (unit_of hm ha)) h₄ hd hs
  have hh := ratio_root ha hb
  rw [h₄] at hh
  have hq := quarter_indices hm ht hh
  by_cases he : orderOf (c/a) = 4
  · rw [he,Finset.union_self] at hl
    have := Finset.card_le_card hl
    unfold Limit
    omega
  obtain ⟨hu,hv⟩ := small_indices hm ht (ratio_root ha hc) h₂ he
  have := (Finset.card_le_card hl).trans (Finset.card_union_le _ _)
  unfold Limit
  omega

theorem quarter_limit (hm : 0 < m) (ht : 3 ∣ m) (ha : a^m = 1) (hb : b^m = 1)
    (hc : c^m = 1) (hd : d^m = 1) (hs : a+b+c+d ≠ 0)
    (h₁ : orderOf (b/a) = 4) (h₂ : orderOf (d/c) = 4) :
    Limit m (sums m a b c d) (orderOf (c/a) ≠ 8 ∧ orderOf (d/a) ≠ 8) := by
  rcases quarter_product h₁ (not_zero (unit_of hm hc)) h₂ with he|he
  · obtain ⟨h,h'⟩ := quarter_bound hm ht ha hb hc h₁ he hs
    exact ⟨h,fun hh => h' hh.1⟩
  · obtain ⟨h,h'⟩ := quarter_bound hm ht ha hb hd h₁ he
      (by rwa [add_right_comm (a+b)] : a+b+d+c ≠ 0)
    have hv : sums m a b c d = sums m a b d c := by
      ext j
      rw [mem_sums,mem_sums,add_right_comm (a^j+b^j)]
    rw [hv]
    exact ⟨h,fun hh => h' hh.2⟩

end Poly.TriSeven
