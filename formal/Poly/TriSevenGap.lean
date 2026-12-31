module

public import Poly.TriSevenFrequency

@[expose] public section

/-! Sorting the four reduced orientations on the n-point circle.
The closest spacing controls both the number of empty probes and
the spread of the two extreme representatives. -/
noncomputable section
namespace Poly.TriSeven
open Hepta Complex

private theorem sorted (R : Fin 4 → ℕ) :
    ∃ i j k l, i ≠ j ∧ j ≠ k ∧ k ≠ l ∧ l ≠ i ∧
      R i ≤ R j ∧ R j ≤ R k ∧ R k ≤ R l ∧ ∀ x, x = i ∨ x = j ∨ x = k ∨ x = l := by
  let S := (Finset.univ : Finset (Fin 4))
  obtain ⟨i,hi,hi'⟩ := Finset.exists_min_image S R (by simp [S])
  let A := S.erase i
  have ha : A.card = 3 := by rw [Finset.card_erase_of_mem hi]; decide
  obtain ⟨j,hj,hj'⟩ := Finset.exists_min_image A R (Finset.card_pos.mp (by omega))
  let B := A.erase j
  have hb : B.card = 2 := by rw [Finset.card_erase_of_mem hj,ha]
  obtain ⟨k,hk,hk'⟩ := Finset.exists_min_image B R (Finset.card_pos.mp (by omega))
  have hc : (B.erase k).card = 1 := by rw [Finset.card_erase_of_mem hk,hb]
  obtain ⟨l,hl⟩ := Finset.card_eq_one.mp hc
  have hm : l ∈ B.erase k := by simp [hl]
  obtain ⟨h₁,h₂⟩ := Finset.mem_erase.mp hm
  obtain ⟨h₃,h₄⟩ := Finset.mem_erase.mp hk
  refine ⟨i,j,k,l,(Finset.mem_erase.mp hj).1.symm,h₃.symm,h₁.symm,
    (Finset.mem_erase.mp (Finset.mem_erase.mp h₂).2).1,
    hi' j (Finset.mem_univ _),hj' k h₄,hk' l h₂,fun x => ?_⟩
  by_cases h : x = i
  · exact Or.inl h
  by_cases g : x = j
  · exact Or.inr (Or.inl g)
  by_cases f : x = k
  · exact Or.inr (Or.inr (Or.inl f))
  have hh : x ∈ B.erase k := Finset.mem_erase.mpr ⟨f,Finset.mem_erase.mpr
    ⟨g,Finset.mem_erase.mpr ⟨h,Finset.mem_univ _⟩⟩⟩
  rw [hl,Finset.mem_singleton] at hh
  exact Or.inr (Or.inr (Or.inr hh))

variable {n : ℕ} {Q : Fin 4 → ℂ} {P : Set ℂ} {d : ℂ}

theorem spacing (R : Fin 4 → ℕ) (h : ∀ i, R i < n) :
    ∃ s : ℕ, 4*s ≤ n ∧ (∃ i j, i ≠ j ∧ (R i+s = R j ∨ R i+s = R j+n)) ∧
      (∃ i, 2*R i+3*s ≤ 2*(n/2) ∨ 2*(n/2)+3*s ≤ 2*R i) ∧
      (4*s = n → ∃ a, ∀ i, ∃ t, R i = a+s*t) := by
  obtain ⟨i,j,k,l,hi,hj,hk,hl,ha,hb,hc,hd⟩ := sorted R
  let s := min (min (R j-R i) (R k-R j)) (min (R l-R k) (R i+n-R l))
  have hn := h l
  have h₁ : s ≤ R j-R i := (min_le_left ..).trans (min_le_left ..)
  have h₂ : s ≤ R k-R j := (min_le_left ..).trans (min_le_right ..)
  have h₃ : s ≤ R l-R k := (min_le_right ..).trans (min_le_left ..)
  have h₄ : s ≤ R i+n-R l := (min_le_right ..).trans (min_le_right ..)
  refine ⟨s,by omega,?_,?_,?_⟩
  · have he : s = R j-R i ∨ s = R k-R j ∨ s = R l-R k ∨ s = R i+n-R l := by
      unfold s
      omega
    rcases he with e|e|e|e
    · exact ⟨i,j,hi,Or.inl (by omega)⟩
    · exact ⟨j,k,hj,Or.inl (by omega)⟩
    · exact ⟨k,l,hk,Or.inl (by omega)⟩
    · exact ⟨l,i,hl,Or.inr (by omega)⟩
  · by_cases he : 2*R i+3*s ≤ 2*(n/2)
    · exact ⟨i,Or.inl he⟩
    · exact ⟨l,Or.inr (by omega)⟩
  · intro e
    refine ⟨R i,fun x => ?_⟩
    rcases hd x with rfl|rfl|rfl|rfl
    · exact ⟨0,by omega⟩
    · exact ⟨1,by omega⟩
    · exact ⟨2,by omega⟩
    · exact ⟨3,by omega⟩

def Represents (Q : Fin 4 → ℂ) (n : ℕ) (R : Fin 4 → ℕ) : Prop :=
  ∀ i, R i < n ∧ (Q i * root (3*n)^(n/2))^3 = (root (3*n)^R i)^3

theorem cube_period (hn : 0 < n) : (root (3*n)^n)^3 = 1 := by
  rw [← pow_mul,mul_comm n 3]
  exact (root_primitive (by omega : 0 < 3*n)).pow_eq_one

theorem representatives (hn : 0 < n) (hq : ∀ i, Q i^(3*n) = 1) :
    ∃ R, Represents Q n R := by
  let : NeZero (3*n) := ⟨by omega⟩
  have hh (i : Fin 4) : ∃ k : ℕ, k < n ∧
      (Q i * root (3*n)^(n/2))^3 = (root (3*n)^k)^3 := by
    obtain ⟨k,_,hk⟩ := (root_primitive (by omega : 0 < 3*n)).eq_pow_of_pow_eq_one (hq i)
    refine ⟨(k+n/2)%n,Nat.mod_lt _ hn,?_⟩
    rw [← hk,← pow_add]
    conv_lhs =>
      arg 1
      arg 2
      rw [← Nat.mod_add_div (k+n/2) n]
    rw [pow_add,pow_mul,mul_pow,← pow_mul _ ((k+n/2)/n),mul_comm ((k+n/2)/n),pow_mul _ 3,cube_period hn,one_pow,mul_one]
  choose R hr using hh
  exact ⟨R,hr⟩

variable {R : Fin 4 → ℕ} {s : ℕ}

theorem equal_gaps (hn : 0 < n) (h : Represents Q n R) (hs : 4*s = n)
    (he : ∃ a, ∀ i, ∃ t, R i = a+s*t) (hq : ∀ i, Q i ≠ 0) :
    ∀ i j, orderOf (Q i/Q j) ≠ 8 := by
  obtain ⟨a,ha⟩ := he
  have hp : (root (3*n)^s)^12 = 1 := by
    rw [← pow_mul,show s*12 = 3*n by omega]
    exact (root_primitive (by omega : 0 < 3*n)).pow_eq_one
  have hh (i : Fin 4) : (Q i * root (3*n)^(n/2))^12 = (root (3*n)^a)^12 := by
    obtain ⟨t,ht⟩ := ha i
    have he := congrArg (fun x : ℂ => x^4) (h i).2
    rw [← pow_mul _ 3 4,← pow_mul _ 3 4] at he
    rw [show (Q i * root (3*n)^(n/2))^12 = (root (3*n)^R i)^12 from he,ht,pow_add,
      pow_mul (root (3*n)) s,mul_pow,← pow_mul _ t,mul_comm t,pow_mul _ 12,hp,one_pow,mul_one]
  intro i j hi
  have he := (hh i).trans (hh j).symm
  rw [mul_pow,mul_pow (Q j)] at he
  have hn' := (root_primitive (by omega : 0 < 3*n)).ne_zero (by omega)
  have he' := mul_right_cancel₀ (pow_ne_zero 12 (pow_ne_zero _ hn')) he
  have hd : orderOf (Q i/Q j) ∣ 12 := orderOf_dvd_of_pow_eq_one
    (by rw [div_pow,he',div_self (pow_ne_zero _ (hq j))])
  rw [hi] at hd
  omega

theorem gap_cube (hn : 0 < n) (h : Represents Q n R) {i j : Fin 4}
    (he : R i+s = R j ∨ R i+s = R j+n) : (Q i*root (3*n)^s)^3 = (Q j)^3 := by
  have hn' := (root_primitive (by omega : 0 < 3*n)).ne_zero (by omega)
  apply mul_right_cancel₀ (pow_ne_zero 3 (pow_ne_zero (n/2) hn'))
  rw [← mul_pow,← mul_pow,mul_right_comm (Q i),mul_pow,(h i).2,(h j).2,← mul_pow,← pow_add]
  rcases he with e|e
  · rw [e]
  · rw [e,pow_add,mul_pow,cube_period hn,mul_one]

theorem Single.gap (h : Single P Q d (3*n)) (hn : 0 < n) :
    ∃ R, Represents Q n R ∧ ∃ s : ℕ, 4*s ≤ n ∧
      s + (frequencies Q (3*n)).card < n ∧
      (∃ i j, i ≠ j ∧ (Q i*root (3*n)^s)^3 = (Q j)^3) ∧
      ∃ i, 2*R i+3*s ≤ 2*(n/2) ∨ 2*(n/2)+3*s ≤ 2*R i := by
  obtain ⟨R,hr⟩ := representatives hn h.roots
  obtain ⟨s,hs,⟨i,j,hij,he⟩,ht,hl⟩ := spacing R (fun k => (hr k).1)
  refine ⟨R,hr,s,hs,?_,⟨i,j,hij,gap_cube hn hr he⟩,ht⟩
  obtain ⟨ha,hb⟩ := h.frequency_bound
  by_cases hh : 4*s = n
  · have := hb (equal_gaps hn hr hh (hl hh) h.ne)
    omega
  · omega

end Poly.TriSeven
