module

public import Poly.SectorLiftPair

@[expose] public section

/-!
A parity obstruction for a half-turn-paired sector construction.
Even and odd sectors have equal total area. If the number of pairs
is odd, the two coordinate orders must have equal prototype area.
-/
noncomputable section
namespace Poly.Lift
open Set
open scoped Classical
variable {ι : Type*} {d : ℕ} {T : Template} {A : ι → Move}

private theorem weighted_indicator (hd : 2 ≤ d) (f : ℕ → ℝ)
    (hf : ∀ s, f (s%d) = f s) (r : ℕ) (w : ℝ) :
    ∑ s ∈ Finset.range d, f s * (if r ≡ s [MOD d] then w else 0) = f r * w := by
  have hm : r % d ∈ Finset.range d := Finset.mem_range.mpr (Nat.mod_lt _ (by omega))
  rw [Finset.sum_eq_single_of_mem _ hm, ite_eq_left (Nat.mod_modEq r d).symm, hf]
  intro s hs hne
  have h : ¬ r ≡ s [MOD d] := by
    intro e
    rw [Nat.ModEq,Nat.mod_eq_of_lt (Finset.mem_range.mp hs)] at e
    exact hne e.symm
  rw [ite_eq_right h,mul_zero]

private theorem weighted_balance (hd : 2 ≤ d) {B : Finset ι} {C : ℝ}
    (h : ∀ s : ℕ, C = ∑ j ∈ B, ∑ b : Bool,
      if position (A j) b ≡ s [MOD d] then classArea d T b else 0)
    (f : ℕ → ℝ) (hf : ∀ s, f (s%d) = f s) :
    (∑ s ∈ Finset.range d, f s) * C =
      ∑ j ∈ B, ∑ b : Bool, f (position (A j) b) * classArea d T b := by
  rw [Finset.sum_mul]
  calc
    _ = ∑ s ∈ Finset.range d, ∑ j ∈ B, ∑ b : Bool, f s *
        (if position (A j) b ≡ s [MOD d] then classArea d T b else 0) := by
      apply Finset.sum_congr rfl
      intro s _
      rw [h s]
      simp only [Finset.mul_sum]
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun b _ => weighted_indicator hd f hf _ _

private theorem odd_sum_ne_zero {B : Finset ι} (ho : Odd B.card) (r : ι → ℕ) :
    ∑ j ∈ B, (-1 : ℝ) ^ (r j) ≠ 0 := by
  let P (j) := Even (r j)
  have h₁ : ∑ j ∈ B.filter P, (-1 : ℝ) ^ (r j) = ((B.filter P).card : ℝ) := by
    calc
      _ = ∑ _j ∈ B.filter P, (1:ℝ) :=
        Finset.sum_congr rfl fun _ h => (show Even _ from (Finset.mem_filter.mp h).2).neg_one_pow
      _ = _ := by simp
  have h₂ : ∑ j ∈ B.filter (fun j => ¬ P j), (-1 : ℝ) ^ (r j) =
      -((B.filter (fun j => ¬ P j)).card : ℝ) := by
    calc
      _ = ∑ _j ∈ B.filter (fun j => ¬ P j), (-1:ℝ) :=
        Finset.sum_congr rfl fun _ h => (Nat.not_even_iff_odd.mp (Finset.mem_filter.mp h).2).neg_one_pow
      _ = _ := by simp
  rw [← Finset.sum_filter_add_sum_filter_not B P, h₁, h₂, ← sub_eq_add_neg]
  intro e
  have he : (B.filter P).card = (B.filter (fun j => ¬ P j)).card := by
    exact_mod_cast sub_eq_zero.mp e
  have hc := Finset.card_filter_add_card_filter_not (s := B) P
  rw [← he] at hc
  exact (Nat.not_even_iff_odd.mpr ho) ⟨_,hc.symm⟩

private theorem position_sign (m : Move) :
    (-1:ℝ) ^ position m true = -((-1:ℝ) ^ position m false) := by
  rcases m with ⟨r,e,t⟩
  cases e <;> simp [position,pow_succ]

private theorem equal_classes (hd : 2 ≤ d) (he : Even d)
    {B : Finset ι} {C : ℝ} (ho : Odd B.card)
    (h : ∀ s : ℕ, C = ∑ j ∈ B, ∑ b : Bool,
      if position (A j) b ≡ s [MOD d] then classArea d T b else 0) :
    classArea d T false = classArea d T true := by
  have hg := geom_sum_mul (-1:ℝ) d
  rw [he.neg_one_pow, sub_self] at hg
  have hz := (mul_eq_zero.mp hg).resolve_right (by norm_num)
  have hw := weighted_balance hd h (fun s => (-1:ℝ)^s)
    (fun s => pow_eq_pow_of_modEq (Nat.mod_modEq s d) he.neg_one_pow)
  rw [hz,zero_mul] at hw
  have hh : (∑ j ∈ B, (-1:ℝ) ^ position (A j) false) *
      (classArea d T false - classArea d T true) = 0 := by
    rw [Finset.sum_mul, hw]
    apply Finset.sum_congr rfl
    intro j _
    rw [Fintype.sum_bool,position_sign]
    ring
  exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left
    (odd_sum_ne_zero ho (fun j => position (A j) false)))

private theorem integral_multiple {B : Finset ι} {C : ℝ}
    (h : ∀ s : ℕ, C = ∑ j ∈ B, ∑ b : Bool,
      if position (A j) b ≡ s [MOD d] then classArea d T b else 0)
    (he : classArea d T false = classArea d T true) :
    ∃ m : ℕ, C = m * classArea d T true := by
  let P (b) (j) := position (A j) b ≡ 0 [MOD d]
  refine ⟨(B.filter (P true)).card + (B.filter (P false)).card, ?_⟩
  rw [h 0]
  simp only [Fintype.sum_bool, Finset.sum_add_distrib, he, Nat.cast_add, add_mul]
  rw [← Finset.sum_filter,← Finset.sum_filter,Finset.sum_const,Finset.sum_const,
    nsmul_eq_mul,nsmul_eq_mul]

/-- If the number of half-turn pairs is odd and the number of sides
is divisible by four, then half the number of sides divides the number
of pieces. -/
theorem paired_parity [Fintype ι] (hd : 2 ≤ d) (he : Even d) (hl : Legal T A)
    (ht : Tiles d T A) (hp : Paired d A) (ho : Odd (Fintype.card ι / 2)) :
    d ∣ Fintype.card ι := by
  obtain ⟨B,C,hB,hC,h⟩ := paired_area hd hl ht hp
  rw [hB, Nat.mul_div_cancel_left _ (by decide : 0 < 2)] at ho
  have heq := equal_classes hd he ho h
  obtain ⟨m,hm⟩ := integral_multiple h heq
  have hw := weighted_balance hd h (fun _ => 1) (fun _ => rfl)
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
    Fintype.sum_bool, one_mul, heq, hm] at hw
  have hn : classArea d T true ≠ 0 := by
    intro hz
    rw [hm,hz,mul_zero] at hC
    exact (lt_irrefl _ hC)
  have hnat : (2 : ℝ) * B.card = d * (m : ℝ) := by
    apply mul_right_cancel₀ hn
    linarith
  exact ⟨m, hB.trans (by exact_mod_cast hnat)⟩

/-- In particular, with a multiple of eight sides, the paired model
cannot have two modulo four pieces. -/
theorem no_two_mod_four [Fintype ι] (hd : 2 ≤ d) (he : 4 ∣ d) (hl : Legal T A)
    (ht : Tiles d T A) (hp : Paired d A) : Fintype.card ι % 4 ≠ 2 := by
  intro hk
  have he' : Even d := Nat.even_iff.mpr (by omega)
  have ho : Odd (Fintype.card ι / 2) := Nat.not_even_iff_odd.mp (by rw [Nat.even_iff]; omega)
  have := he.trans (paired_parity hd he' hl ht hp ho)
  omega

end Poly.Lift
