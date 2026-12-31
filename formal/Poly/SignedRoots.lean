module

public import Poly.SignedUniformBasic
public import Mathlib.RingTheory.RootsOfUnity.Lemmas

@[expose] public section

/-! Square roots of natural numbers in cyclotomic rings. A direct proof
of the input used in §2 of `families/有符号分割.md` uses the product
of 1−ζʲ over all nonidentity 2n-th roots. The middle factor is 2,
and the remaining conjugate pairs are squares in ℤ[ζ₄ₙ]. -/

noncomputable section
namespace Poly.Signed
open Set Hepta Complex Finset
open scoped ComplexConjugate

private theorem paired_product (l : ℕ) :
    let r := root (2*(l+1))
    ∏ j ∈ range l, ((1-r^(j+1))*(1-conj (r^(j+1)))) = ((l+1:ℕ):ℂ) := by
  intro r
  have hn : 0 < 2*(l+1) := by omega
  have hr : IsPrimitiveRoot r (2*(l+1)) := root_primitive hn
  have hh : r^(l+1) = -1 := Boards.Mesh.half_power hn (by omega)
  have hrev :
      (∏ j ∈ range l, (1-r^(l+1+j+1))) = ∏ j ∈ range l, (1-conj (r^(j+1))) := by
    rw [← prod_range_reflect (fun j => (1-r^(l+1+j+1))) l]
    apply prod_congr rfl
    intro j hj
    have hj' := mem_range.mp hj
    congr 1
    rw [map_pow,show conj r = r⁻¹ from Boards.Mesh.conj_root _,inv_pow]
    apply eq_inv_of_mul_eq_one_left
    rw [← pow_add,show l+1+(l-1-j)+1+(j+1) = 2*(l+1) by omega,hr.pow_eq_one]
  have hp : IsPrimitiveRoot r (l+1+l+1) := by
    rw [show l+1+l+1 = 2*(l+1) by omega]
    exact hr
  have h := hp.prod_one_sub_pow_eq_order
  rw [prod_range_add,prod_range_succ,hh,hrev] at h
  rw [prod_mul_distrib]
  push_cast at h ⊢
  linear_combination (1/2:ℂ) * h

private theorem square_pair {n : ℕ} (hn : 0 < n) (j : ℕ) :
    let z := root (4*n)^j
    (root 4 * (z - conj z))^2 =
      (1 - root (2*n)^j) * (1 - conj (root (2*n)^j)) := by
  intro z
  have h₁ : z^2 = root (2*n)^j := by
    have hq : root (4*n)^2 = root (2*n) := by
      have he : 4*n = 2*(2*n) := by ring
      rw [he]
      have h := root_divides (show 0 < 2*(2*n) by omega) (Nat.dvd_mul_left (2*n) 2)
      rwa [Nat.mul_div_cancel 2 (show 0 < 2*n by omega)] at h
    rw [← hq,← pow_mul,mul_comm j 2,pow_mul]
  have h₂ : z * conj z = 1 := by rw [mul_conj,root_normSq _ _,ofReal_one]
  rw [mul_pow,Boards.Mesh.half_power (by decide : 0 < 4) (by decide : 2*2 = 4),
    ← h₁,map_pow (starRingEnd ℂ) z 2]
  linear_combination (1-z*conj z) * h₂

/-- A single explicit conductor, including for composite n. -/
theorem sqrt_mem (n : ℕ) : (Real.sqrt n : ℂ) ∈ coeff (4*n) := by
  cases n with
  | zero => simp
  | succ l =>
    let n := l+1
    have hn : 0 < n := Nat.succ_pos _
    let z (j : ℕ) := root (4*n)^(j+1)
    let b (j : ℕ) := root 4 * (z j - conj (z j))
    have h₀ : 0 < 4*n := by omega
    have hb : (∏ j ∈ range l, b j) ∈ coeff (4*n) := by
      apply Subring.prod_mem
      intro j _
      have hz : z j ∈ coeff (4*n) := (coeff _).pow_mem (root_mem _) _
      exact (coeff _).mul_mem (coeff_mono h₀ (Nat.dvd_mul_right 4 n) (root_mem 4))
        ((coeff _).sub_mem hz (coeff_conj h₀ hz))
    have he : (Real.sqrt n : ℂ)^2 = (∏ j ∈ range l, b j)^2 := by
      rw [← ofReal_pow,Real.sq_sqrt (by positivity),ofReal_natCast,← Finset.prod_pow]
      rw [← paired_product l]
      apply prod_congr rfl
      exact fun j _ => (square_pair hn (j+1)).symm
    change (Real.sqrt n : ℂ) ∈ coeff (4*n)
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with e|e
    · rwa [e]
    · rw [e]
      exact (coeff _).neg_mem hb

def conductor (p q : ℕ) := 8*(q*(p+q))

theorem conductor_pos (p : ℕ) {q : ℕ} (hq : 0 < q) : 0 < conductor p q := by
  unfold conductor
  positivity

theorem conductor_even (p q : ℕ) : Even (conductor p q) := by
  exact ⟨4*(q*(p+q)),by unfold conductor; ring⟩

theorem multiplier_mem (p : ℕ) {q : ℕ} (hq : 0 < q) :
    (multiplier p q : ℂ) ∈ coeff (conductor p q) := by
  have hd : 4*(q*(p+q)) ∣ conductor p q := ⟨2,by unfold conductor; ring⟩
  apply coeff_mono (conductor_pos p hq) hd
  simpa only [multiplier,Nat.cast_mul,Nat.cast_add] using sqrt_mem (q*(p+q))

end Poly.Signed
