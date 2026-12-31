module

public import Poly.TriSevenOne

@[expose] public section

/-! Frequencies for which a specified pair cancels are counted by
an injection into two residue classes modulo six. -/
noncomputable section
namespace Poly.TriSeven
open Hepta Complex

def indices (m n : ℕ) := (Finset.range m).filter fun j => ¬ 3 ∣ j ∧ n ∣ 2*j ∧ ¬ n ∣ j

variable {m n j : ℕ} {u v : ℂ}

@[simp] theorem mem_indices :
    j ∈ indices m n ↔ j < m ∧ ¬ 3 ∣ j ∧ n ∣ 2*j ∧ ¬ n ∣ j := by simp [indices]

theorem cancel_index (hj : j < m) (h₃ : ¬ 3 ∣ j) (hu : u ≠ 0)
    (he : u^j + v^j = 0) : j ∈ indices m (orderOf (v/u)) := by
  have hh : (v/u)^j = -1 := by
    rw [div_pow,eq_neg_of_add_eq_zero_right he,neg_div,div_self (pow_ne_zero j hu)]
  rw [mem_indices,orderOf_dvd_iff_pow_eq_one,orderOf_dvd_iff_pow_eq_one,mul_comm 2 j,
    pow_mul,hh]
  exact ⟨hj,h₃,by norm_num,by norm_num⟩

theorem indices_parity (hj : j ∈ indices m n) : 2 ∣ n ∧ ¬ 3 ∣ n := by
  obtain ⟨_,h₁,h₂,h₃⟩ := mem_indices.mp hj
  constructor
  · by_contra hn
    have hh := Nat.prime_two.coprime_iff_not_dvd.mpr hn
    exact h₃ (hh.symm.dvd_of_dvd_mul_left h₂)
  · intro hn
    exact h₁ ((Nat.prime_three.dvd_mul.mp (hn.trans h₂)).resolve_left (by decide))

private theorem quotient (hj : j ∈ indices m n) :
    n*(2*j/n) = 2*j ∧ ¬ 2 ∣ 2*j/n ∧ ¬ 3 ∣ 2*j/n := by
  obtain ⟨_,h₁,h₂,h₃⟩ := mem_indices.mp hj
  have he := Nat.mul_div_cancel' h₂
  refine ⟨he,?_,?_⟩
  · rintro ⟨k,hk⟩
    rw [hk,mul_left_comm] at he
    exact h₃ ⟨k,(Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) he).symm⟩
  · intro h
    have hn : 3 ∣ 2*j := by rw [← he]; exact dvd_mul_of_dvd_right h _
    exact h₁ ((Nat.prime_three.dvd_mul.mp hn).resolve_left (by decide))

theorem count_indices (hm : 0 < m) (hd : 3 ∣ m) (hn : n ∣ m) :
    3*n*(indices m n).card ≤ 2*m := by
  rcases (indices m n).eq_empty_or_nonempty with he|⟨j,hj⟩
  · simp [he]
  have h₃ := (indices_parity hj).2
  have hp : 0 < n := Nat.pos_of_dvd_of_pos hn hm
  obtain ⟨k,hk⟩ := hn
  rw [hk] at hd
  obtain ⟨l,hl⟩ := (Nat.prime_three.dvd_mul.mp hd).resolve_left h₃
  rw [hl] at hk
  let F (i : ℕ) := (2*i/n/6,2*i/n%6)
  have hs : Set.MapsTo F ↑(indices m n) ↑(Finset.range l ×ˢ ({1,5} : Finset ℕ)) := by
    intro i hi
    obtain ⟨he,h₂,ht⟩ := quotient hi
    have h₁ : 2*i/n < 6*l := by
      apply (Nat.mul_lt_mul_left hp).mp
      rw [he]
      have hh := (mem_indices.mp hi).1
      rw [hk] at hh
      linarith
    simp only [Finset.mem_coe,Finset.mem_product,F,Finset.mem_range,Finset.mem_insert,
      Finset.mem_singleton]
    omega
  have hin : Set.InjOn F ↑(indices m n) := by
    intro i hi j hj he
    have h₁ := (quotient hi).1
    have h₂ := (quotient hj).1
    simp only [F,Prod.mk.injEq] at he
    have hh : 2*i/n = 2*j/n := by omega
    rw [hh] at h₁
    omega
  have hh := Finset.card_le_card_of_injOn F hs hin
  rw [Finset.card_product,Finset.card_range,show ({1,5} : Finset ℕ).card = 2 by decide] at hh
  exact (Nat.mul_le_mul_left (3*n) hh).trans (by rw [hk]; exact le_of_eq (by ring))

theorem small_indices (hm : 0 < m) (hd : 3 ∣ m) (hn : n ∣ m) (h₂ : n ≠ 2) (h₄ : n ≠ 4) :
    12*(indices m n).card ≤ m ∧ (12*(indices m n).card = m → n = 8) := by
  rcases (indices m n).eq_empty_or_nonempty with he|⟨j,hj⟩
  · simp [he,hm.ne]
  obtain ⟨he,h₃⟩ := indices_parity hj
  have hl : 8 ≤ n := by omega
  have hc := count_indices hm hd hn
  have hp := Finset.card_pos.mpr (show (indices m n).Nonempty from ⟨j,hj⟩)
  exact ⟨by nlinarith,fun _ => by nlinarith⟩

theorem quarter_indices (hm : 0 < m) (hd : 3 ∣ m) (hn : 4 ∣ m) :
    6*(indices m 4).card ≤ m := by
  have := count_indices hm hd hn
  omega

theorem ratio_root (hu : u^m = 1) (hv : v^m = 1) : orderOf (v/u) ∣ m :=
  orderOf_dvd_of_pow_eq_one (by rw [div_pow,hv,hu,div_one])

theorem ratio_square (hu : u ≠ 0) (h₂ : orderOf (v/u) = 2) : v = -u := by
  have he : (v/u)^2 = 1 := by rw [← h₂,pow_orderOf_eq_one]
  rcases sq_eq_one_iff.mp he with hh|hh
  · rw [hh,orderOf_one] at h₂
    omega
  · exact (div_eq_iff hu).mp hh |>.trans (neg_one_mul _)

end Poly.TriSeven
