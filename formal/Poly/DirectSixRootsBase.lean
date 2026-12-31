module

public import Poly.DirectSixModesOrder
public import Poly.DirectSixShort
public import Poly.DirectSixDirections

@[expose] public section

/-! Cyclotomic consequences used for both six-term classifications. -/

noncomputable section
namespace Poly.DirectSix.Roots
open Hepta Finset Polynomial Modes

variable {n m p t : ℕ}

/-- A polynomial with rational coefficients vanishes on all primitive
m-th roots as soon as it vanishes on one of them. -/
theorem coprime_sum (hm : 0<m) (hn : n.Coprime m) (x : Fin 6 → ℂ)
    (hx : ∀ i, x i ^ m = 1) (hs : ∑ i, x i = 0) : ∑ i, x i ^ n = 0 := by
  let : NeZero m := ⟨hm.ne'⟩
  have hr := root_primitive hm
  choose k _ hk using fun i => hr.eq_pow_of_pow_eq_one (hx i)
  let f : ℚ[X] := ∑ i, Polynomial.X ^ k i
  have hf (z : ℂ) : aeval z f = ∑ i, z ^ k i := by simp [f]
  have h₁ : aeval (root m) f = 0 := by simpa only [hf,hk] using hs
  have hd := minpoly.dvd ℚ (root m) h₁
  have hr' := hr.pow_of_coprime n hn
  rw [← hr.minpoly_eq_cyclotomic_of_irreducible (cyclotomic.irreducible_rat hm),
    hr'.minpoly_eq_cyclotomic_of_irreducible (cyclotomic.irreducible_rat hm)] at hd
  obtain ⟨g,hg⟩ := hd
  have h₂ : aeval (root m ^ n) f = 0 := by rw [hg,map_mul,minpoly.aeval,zero_mul]
  rw [hf] at h₂
  refine Eq.trans (sum_congr rfl ?_) h₂
  intro i _
  rw [← hk,← pow_mul,mul_comm, pow_mul]

/-- If the n-th powers have a nonzero sum, some prime factor of n
already divides the actual period. -/
theorem shared_prime (ho : Odd n) (h3 : ¬3∣n) (hm : 0<m) (x : Fin 6 → ℂ)
    (hx : ∀ i, x i ^ m = 1) (hs : ∑ i, x i = 0) (hn : ∑ i, x i ^ n ≠ 0) :
    ∃ p, Nat.Prime p ∧ 5 ≤ p ∧ p ∣ n ∧ p ∣ m := by
  have hg : n.gcd m ≠ 1 := fun h => hn (coprime_sum hm h x hx hs)
  obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd hg
  have hpn := hd.trans (Nat.gcd_dvd_left n m)
  refine ⟨p,hp,?_,hpn,hd.trans (Nat.gcd_dvd_right n m)⟩
  have h2 := hp.two_le
  by_contra! hl
  interval_cases p
  · exact ho.not_two_dvd_nat hpn
  · exact h3 hpn
  · exact (by decide : ¬Nat.Prime 4) hp

private theorem last_equal (p : ℕ) (z : ℂ) (c : Fin (p+1) → Cyc t)
    (hi : LinearIndependent (Cyc t) (fun a : Fin p => z ^ a.val))
    (hz : ∑ a : Fin (p+1), z ^ a.val = 0)
    (hs : ∑ a, c a • (z ^ a.val) = 0) :
    ∀ a, c a = c (Fin.last p) := by
  let d := c (Fin.last p)
  have he : ∑ a, (c a - d) • (z ^ a.val) = 0 := by
    simp only [sub_smul,sum_sub_distrib,← smul_sum,hs,hz,smul_zero,sub_zero]
  rw [Fin.sum_univ_castSucc,sub_self,zero_smul,add_zero] at he
  have hh := Fintype.linearIndependent_iff.mp hi (fun i => c i.castSucc - d) he
  intro a
  refine Fin.lastCases rfl (fun i => sub_eq_zero.mp (hh i)) a

/-- Over the field of t-th roots, a relation among the first p powers
of a primitive p-th root has constant coefficients when p does not divide t. -/
theorem p_coeff (hp : Nat.Prime p) (ht : 0<t) (hpt : ¬p∣t)
    (c : Fin p → Cyc t) (hs : ∑ a, c a • (root p ^ a.val) = 0) :
    ∀ a b, c a = c b := by
  have hi := independent_blocks ht hp.pos
  have hB : blocks t p = p-1 := by
    rw [blocks, (hp.coprime_iff_not_dvd.mpr hpt).symm.lcm_eq_mul,mul_comm t,
      Nat.totient_mul_of_prime_of_not_dvd hp hpt,
      Nat.mul_div_cancel _ (Nat.totient_pos.mpr ht)]
  rw [hB] at hi
  have hz := (root_primitive hp.pos).geom_sum_eq_zero hp.one_lt
  rw [← Fin.sum_univ_eq_sum_range] at hz
  cases p with
  | zero => exact (hp.ne_zero rfl).elim
  | succ q =>
    have h := last_equal q _ c hi hz hs
    exact fun a b => (h a).trans (h b).symm

/-- If p already divides t, adjoining a primitive pt-th root gives
p independent powers over the field of t-th roots. -/
theorem pt_coeff (hp : Nat.Prime p) (ht : 0<t) (hpt : p∣t)
    (c : Fin p → Cyc t) (hs : ∑ a, c a • (root (p*t) ^ a.val) = 0) :
    ∀ a, c a = 0 := by
  have hi := independent_blocks ht (Nat.mul_pos hp.pos ht)
  have hB : blocks t (p*t) = p := by
    rw [blocks,Nat.lcm_eq_right (dvd_mul_left t p),Nat.totient_mul_of_dvd hpt,
      Nat.mul_div_cancel _ (Nat.totient_pos.mpr ht)]
  rw [hB] at hi
  exact Fintype.linearIndependent_iff.mp hi c hs

end Poly.DirectSix.Roots
