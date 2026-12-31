module

public import Poly.Basic
public import Mathlib.Tactic.LinearCombination

@[expose] public section

/-! The direction equations of `hexagon/polygon-strips.zh.md`.
Eliminating the signed counts for offsets one and two gives a recurrence
with integer data. Its coefficient is integral, by iterating the operator
minus its integer part. No discrete Fourier analysis is needed. -/

noncomputable section
namespace Poly.HexStrip
open Set
open scoped Fin.NatCast

variable {n k : ℕ} [NeZero n]

/-- x counts strips in an unoriented direction, d is their signed count.
The slope absorbs the normalization and is allowed to depend on the offset. -/
structure Counts (n k : ℕ) [NeZero n] where
  x : Fin n → ℕ
  d : Fin n → ℤ
  balance : ∀ r : Fin n, r ≠ 0 → ∃ a : ℝ, ∀ i : Fin n,
    ((n:ℝ) * x i - k) + ((n:ℝ) * x (i+r) - k) = a * ((d (i+r):ℝ) - d i)

namespace Counts

private theorem constant_increments (r : Fin n) (f g : Fin n → ℝ)
    (hf : ∀ i, f (i+r) = f i) (hg : ∀ i, f i = g (i+r) - g i) (i : Fin n) :
    f i = 0 := by
  have he (j) : (f j)^2 = f (j+r) * g (j+r) - f j * g j := by
    rw [hf,← mul_sub,← hg,pow_two]
  have h : ∑ j, (f j)^2 = 0 := by
    simp_rw [he]
    rw [Finset.sum_sub_distrib]
    exact sub_eq_zero.mpr (Equiv.sum_comp (Equiv.addRight r) (fun j => f j * g j))
  exact sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp h i
    (Finset.mem_univ i))

/-- If the recurrence coefficient has nonzero fractional part, a nonzero
integer entry yields arbitrarily small nonzero integers. -/
private theorem integral_factor (f : Fin n → ℝ) (hf : ∀ i, ∃ z : ℤ, f i = z)
    (hne : ∃ j, f j ≠ 0) {a : ℝ} (he : ∀ i, f (i-1) + f (i+1) = a * f i) :
    ∃ z : ℤ, a = z := by
  have pow_int (m : ℕ) (i : Fin n) : ∃ z : ℤ, Int.fract a ^ m * f i = z := by
    induction m generalizing i with
    | zero => simpa using hf i
    | succ m ih =>
      obtain ⟨x,hx⟩ := ih (i-1)
      obtain ⟨y,hy⟩ := ih (i+1)
      obtain ⟨z,hz⟩ := ih i
      refine ⟨x + y - ⌊a⌋ * z,?_⟩
      push_cast
      rw [← hx,← hy,← hz,pow_succ,← mul_add,he]
      unfold Int.fract
      ring
  have h : Int.fract a = 0 := by
    by_contra h
    obtain ⟨j,hj⟩ := hne
    have hp := lt_of_le_of_ne (Int.fract_nonneg a) (Ne.symm h)
    obtain ⟨m,hm⟩ := exists_pow_lt_of_lt_one (one_div_pos.mpr (abs_pos.mpr hj))
      (Int.fract_lt_one a)
    obtain ⟨z,hz⟩ := pow_int m j
    have hn : z ≠ 0 := by
      intro e
      exact mul_ne_zero (pow_ne_zero m h) hj (hz.trans (by rw [e,Int.cast_zero]))
    have h1 : (1:ℝ) ≤ |(z:ℝ)| := by exact_mod_cast Int.one_le_abs hn
    rw [← hz,abs_mul,abs_of_pos (pow_pos hp m)] at h1
    exact h1.not_gt ((lt_div_iff₀ (abs_pos.mpr hj)).mp hm)
  obtain ⟨z,hz⟩ := Int.fract_eq_zero_iff.mp h
  exact ⟨z,hz.symm⟩

private theorem small_factor (f : Fin n → ℝ) (hf : ∀ i, ∃ z : ℤ, f i = z)
    (hne : ∃ j, f j ≠ 0) {a : ℝ} (he : ∀ i, f (i-1) + f (i+1) = a * f i) :
    a = -2 ∨ a = -1 ∨ a = 0 ∨ a = 1 ∨ a = 2 := by
  obtain ⟨z,hz⟩ := integral_factor f hf hne he
  obtain ⟨j,hj⟩ := hne
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ (fun i => |f i|) ⟨j,Finset.mem_univ _⟩
  have hp : 0 < |f i| := (abs_pos.mpr hj).trans_le (hi j (Finset.mem_univ _))
  have h : |a| ≤ 2 := by
    apply (mul_le_mul_iff_left₀ hp).mp
    rw [← abs_mul,← he,two_mul]
    exact (abs_add_le _ _).trans (add_le_add (hi _ (Finset.mem_univ _)) (hi _ (Finset.mem_univ _)))
  rw [hz] at h ⊢
  have h' : |z| ≤ 2 := by exact_mod_cast h
  obtain ⟨hl,hr⟩ := abs_le.mp h'
  interval_cases z <;> norm_num

private theorem cast_ne {r : ℕ} (hr : 0 < r) (hlt : r < n) : (r : Fin n) ≠ 0 := by
  intro h
  have he := congrArg Fin.val h
  rw [Fin.val_natCast,Nat.mod_eq_of_lt hlt, Fin.val_zero] at he
  exact hr.ne' he

variable (C : Counts n k)

def centered (i : Fin n) : ℝ := (n:ℝ)*C.x i - k

theorem centered_int (i : Fin n) : ∃ z : ℤ, C.centered i = z := by
  exact ⟨(n:ℤ) * C.x i - k,by simp [centered]⟩

/-- No nonzero period can occur unless every count is equal. -/
theorem period_zero {r : Fin n} (hr : r ≠ 0) (h : ∀ i, C.centered (i+r) = C.centered i) :
    ∀ i, C.centered i = 0 := by
  obtain ⟨a,ha⟩ := C.balance r hr
  apply constant_increments r C.centered (fun i => a/2 * C.d i) h
  intro i
  have e : C.centered i + C.centered (i+r) = a * ((C.d (i+r):ℝ) - C.d i) := ha i
  rw [h] at e
  linear_combination e / 2

private theorem recurrence (hn : 5 ≤ n) (hne : ∃ i, C.centered i ≠ 0) :
    ∃ c : ℝ, ∀ i, C.centered (i-1) + C.centered (i+1) = c*C.centered i := by
  have h₁ : (1 : Fin n) ≠ 0 := by simpa using cast_ne (r := 1) (by decide) (show 1 < n by omega)
  have h₂ : (2 : Fin n) ≠ 0 := by simpa using cast_ne (r := 2) (by decide) (show 2 < n by omega)
  obtain ⟨a,ha⟩ := C.balance 1 h₁
  obtain ⟨b,hb⟩ := C.balance 2 h₂
  have eq (i) : (a-b)*(C.centered (i-1) + C.centered (i+1)) = 2*b*C.centered i := by
    have e := ha (i-1)
    have e' := hb (i-1)
    rw [sub_add_cancel] at e
    rw [show i-1+2 = i+(1:Fin n) by rw [show (2:Fin n) = 1+1 by norm_num,← add_assoc,
      sub_add_cancel]] at e'
    unfold centered
    linear_combination a * e' - b * e - b * ha i
  have hab : a-b ≠ 0 := by
    intro h
    obtain ⟨j,hj⟩ := hne
    have e := eq j
    rw [h,zero_mul] at e
    have hb' := (mul_eq_zero.mp ((mul_eq_zero.mp e.symm).resolve_right hj)).resolve_left two_ne_zero
    have hp (i) : C.centered (i+2) = C.centered i := by
      have he := ha i
      have he' := ha (i+1)
      rw [sub_eq_zero.mp h,hb',zero_mul] at he he'
      rw [show i+2 = i+1+(1:Fin n) by rw [add_assoc]; norm_num]
      unfold centered
      linarith
    exact hj (C.period_zero h₂ hp j)
  refine ⟨2*b/(a-b),fun i => ?_⟩
  rw [div_mul_eq_mul_div,eq_div_iff hab,mul_comm]
  exact eq i

private theorem period_of_second_difference (f : Fin n → ℝ) (r : Fin n)
    (hf : ∀ i, f (i+r+r) - 2*f (i+r) + f i = 0) (i) : f (i+r) = f i := by
  apply sub_eq_zero.mp
  exact constant_increments r (fun i => f (i+r) - f i) f (fun j => by
    linarith [hf j]) (fun _ => rfl) i

/-- The sole nonconstant possibility has six axes and the order-six
recurrence. The period-four case is excluded here by the hypothesis. -/
theorem uniform_or_six (hn : 5 ≤ n) :
    (∀ i, C.centered i = 0) ∨
    (n = 6 ∧ ∀ i, C.centered (i-1) + C.centered (i+1) = C.centered i) := by
  by_cases hz : ∀ i, C.centered i = 0
  · exact Or.inl hz
  have hne : ∃ i, C.centered i ≠ 0 := not_forall.mp hz
  obtain ⟨a,ha⟩ := C.recurrence hn hne
  have e (i : Fin n) (j : ℕ) :
      C.centered (i + j) + C.centered (i + (j+2 : ℕ)) = a * C.centered (i + (j+1 : ℕ)) := by
    have he := ha (i + j + 1)
    rw [add_sub_cancel_right,add_assoc (i + (j:Fin n)),one_add_one_eq_two] at he
    simpa only [Nat.cast_add,Nat.cast_one,Nat.cast_ofNat,← add_assoc] using he
  rcases small_factor _ C.centered_int hne ha with h|h|h|h|h
  · left
    apply C.period_zero (cast_ne (r := 2) (by decide) (by omega))
    apply period_of_second_difference
    intro i
    have h₀ := e i 0
    have h₁ := e i 1
    have h₂ := e i 2
    norm_num [h,add_assoc] at h₀ h₁ h₂ ⊢
    linarith
  · left
    apply C.period_zero (cast_ne (r := 3) (by decide) (by omega))
    intro i
    have h₀ := e i 0
    have h₁ := e i 1
    norm_num [h] at h₀ h₁ ⊢
    linarith
  · left
    apply C.period_zero (cast_ne (r := 4) (by decide) (by omega))
    intro i
    have h₀ := e i 0
    have h₂ := e i 2
    norm_num [h] at h₀ h₂ ⊢
    linarith
  · right
    refine ⟨?_,by simpa only [h,one_mul] using ha⟩
    by_contra hn6
    have hr : ((6:ℕ) : Fin n) ≠ 0 := by
      by_cases h6 : 6 < n
      · exact cast_ne (by decide) h6
      have : n = 5 := by omega
      subst n
      intro he
      have hf := congrArg Fin.val he
      rw [Fin.val_natCast,Fin.val_zero] at hf
      omega
    apply hz
    apply C.period_zero hr
    intro i
    have h₀ := e i 0
    have h₁ := e i 1
    have h₂ := e i 2
    have h₃ := e i 3
    have h₄ := e i 4
    norm_num [h] at h₀ h₁ h₂ h₃ h₄ ⊢
    linarith
  · left
    apply C.period_zero (cast_ne (r := 1) (by decide) (by omega))
    apply period_of_second_difference
    intro i
    have h₀ := e i 0
    norm_num [h,add_assoc] at h₀ ⊢
    linarith

/-- A common factor of the direction counts can be taken out before
testing divisibility by n. This also handles the exceptional six-axis case. -/
theorem factor {f : ℕ} (hn : 5 ≤ n) (hf : ∀ i, f ∣ C.x i) : n*f ∣ k := by
  have h (i) : n*f ∣ n*C.x i := Nat.mul_dvd_mul_left _ (hf i)
  rcases C.uniform_or_six hn with he|⟨_,he⟩
  · have e : n*C.x 0 = k := by exact_mod_cast (sub_eq_zero.mp (he 0))
    exact e ▸ h 0
  · have e : n*C.x (0-1) + n*C.x (0+1) = n*C.x 0 + k := by
      have h0 := he 0
      unfold centered at h0
      apply Nat.cast_injective (R := ℝ)
      push_cast
      linarith
    exact (Nat.dvd_add_iff_right (h 0)).mpr (e ▸ dvd_add (h (0-1)) (h (0+1)))

include C in
theorem dvd (hn : 5 ≤ n) : n ∣ k := by
  simpa using C.factor hn (fun i => one_dvd (C.x i))

/-- The perpendicular-pair rectangle count is f times a square. Once every
direction count is a multiple of f, the square must be even, hence a
multiple of four. -/
theorem twice_dvd {f g : ℕ} (hn : 5 ≤ n) (hk : 0 < k) (hf : ∀ i, f ∣ C.x i)
    (he : 2*k = n*f*g^2) : 2*n ∣ k := by
  obtain ⟨a,ha⟩ := C.factor hn hf
  have hnf : 0 < n*f := Nat.pos_of_mul_pos_right (ha.symm.trans_gt hk)
  have e : g^2 = 2*a := by
    apply Nat.mul_left_cancel hnf
    rw [← he,ha]
    ring
  obtain ⟨b,hb⟩ := Nat.prime_two.dvd_of_dvd_pow (show 2 ∣ g^2 from ⟨a,e⟩)
  have ea : a = 2*b^2 := by
    apply Nat.mul_left_cancel (show 0 < 2 by decide)
    rw [← e,hb]
    ring
  exact ⟨f*b^2,by rw [ha,ea]; ring⟩

end Counts
end Poly.HexStrip
