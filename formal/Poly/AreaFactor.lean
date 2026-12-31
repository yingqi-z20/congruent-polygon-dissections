module

public import Poly.AreaRational
public import Poly.Basic
public import Mathlib.RingTheory.RootsOfUnity.Lemmas

@[expose] public section

/-! Divisibility of the single cyclotomic multiplier clearing all
nontrivial roots of odd order dividing s. No field norms are required. -/

noncomputable section
namespace Poly.Area
open Hepta Denom

variable {R : RingC} {x y t u : ℂ} {n m s : ℕ}

/-- Divisibility inside the specified ring, written with ambient coordinates. -/
def Factor (R : RingC) (x y : ℂ) := ∃ z ∈ R, y = x*z

namespace Factor

theorem apply (h : Factor R x y) (ht : x*t ∈ R) : y*t ∈ R := by
  obtain ⟨z,hz,rfl⟩ := h
  rw [mul_right_comm]
  exact R.mul_mem ht hz

theorem mul (h : Factor R x y) {a b : ℂ} (g : Factor R a b) : Factor R (x*a) (y*b) := by
  obtain ⟨z,hz,rfl⟩ := h
  obtain ⟨w,hw,rfl⟩ := g
  exact ⟨z*w,R.mul_mem hz hw, by ring⟩

theorem trans (h : Factor R x y) (g : Factor R y t) : Factor R x t := by
  obtain ⟨z,hz,rfl⟩ := h
  obtain ⟨w,hw,rfl⟩ := g
  exact ⟨z*w,R.mul_mem hz hw, mul_assoc ..⟩

theorem pow (h : Factor R x y) (k : ℕ) : Factor R (x^k) (y^k) := by
  obtain ⟨z,hz,rfl⟩ := h
  exact ⟨_,R.pow_mem hz k, mul_pow ..⟩

theorem prod {ι : Type*} {I : Finset ι} {f g : ι → ℂ}
    (h : ∀ i ∈ I, Factor R (f i) (g i)) : Factor R (∏ i ∈ I, f i) (∏ i ∈ I, g i) := by
  classical
  induction I using Finset.induction_on with
  | empty => exact ⟨1,R.one_mem,by simp⟩
  | @insert a I ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact (h a (Finset.mem_insert_self ..)).mul (ih fun i hi =>
      h i (Finset.mem_insert_of_mem hi))

theorem geometric (hu : u ∈ R) (j : ℕ) : Factor R (u-1) (u^j-1) :=
  ⟨_,R.sum_mem (fun i (_ : i ∈ Finset.range j) => R.pow_mem hu i),
    by rw [mul_comm, geom_sum_mul]⟩

theorem order (hu : u ∈ R) (hp : IsPrimitiveRoot u n) (hm : m < n) :
    Factor R ((u-1)^m) n := by
  obtain ⟨z,hz,he⟩ := hp.self_sub_one_pow_dvd_order hm
  exact ⟨z, Algebra.adjoin_le (Set.singleton_subset_iff.mpr hu) hz, he.trans (mul_comm ..)⟩

end Factor

theorem root_mem_of_dvd (hn : 0 < n) (hr : root n ∈ R) (hd : m ∣ n)
    {z : ℂ} (hz : z^m = 1) : z ∈ R := by
  let : NeZero n := ⟨hn.ne'⟩
  obtain ⟨j,rfl⟩ := hd
  have he : z^(m*j) = 1 := by rw [pow_mul,hz,one_pow]
  obtain ⟨k,_,rfl⟩ := (root_primitive hn).eq_pow_of_pow_eq_one he
  exact R.pow_mem hr _

theorem root_mem (hn : 0 < n) (hr : root n ∈ R) (hd : m ∣ n) : root m ∈ R :=
  root_mem_of_dvd hn hr hd (root_primitive (Nat.pos_of_dvd_of_pos hd hn)).pow_eq_one

/-- The sign differs from the manuscript by a unit. -/
def multiplier (s : ℕ) := ∏ p ∈ s.primeFactors, (root p-1)

theorem multiplier_mem (ho : Odd s) (hr : root s ∈ R) : multiplier s ∈ R :=
  R.prod_mem fun _ h => R.sub_mem (root_mem ho.pos hr (Nat.mem_primeFactors.mp h).2.1) R.one_mem

theorem multiplier_sq (ho : Odd s) (hr : root s ∈ R) :
    Factor R (multiplier s ^ 2) (N s) := by
  rw [multiplier, ← Finset.prod_pow, N, Nat.cast_prod]
  apply Factor.prod
  intro p hp
  obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp hp
  have hp2 := hp.two_le
  have hpodd := Nat.odd_iff.mp (ho.of_dvd_nat hd)
  exact Factor.order (root_mem ho.pos hr hd) (root_primitive hp.pos) (by omega)

theorem multiplier_factor (ho : Odd s) (hr : root s ∈ R)
    (hu : u^s = 1) (he : u ≠ 1) : Factor R (u-1) (multiplier s) := by
  have hd := orderOf_dvd_of_pow_eq_one hu
  have ht := Nat.pos_of_dvd_of_pos hd ho.pos
  obtain ⟨p,hp,hp'⟩ := Nat.exists_prime_and_dvd (mt orderOf_eq_one_iff.mp he)
  have hmem := Nat.mem_primeFactors.mpr ⟨hp,hp'.trans hd,ho.pos.ne'⟩
  let : NeZero (orderOf u) := ⟨ht.ne'⟩
  have hpow : root p ^ orderOf u = 1 := by
    obtain ⟨k,hk⟩ := hp'
    rw [hk,pow_mul,(root_primitive hp.pos).pow_eq_one,one_pow]
  obtain ⟨j,_,hj⟩ := (IsPrimitiveRoot.orderOf u).eq_pow_of_pow_eq_one hpow
  apply (Factor.geometric (root_mem_of_dvd ho.pos hr (dvd_refl s) hu) j).trans
  rw [hj]
  refine ⟨_,R.prod_mem (t := s.primeFactors.erase p) (fun q hq => R.sub_mem (root_mem ho.pos hr
      (Nat.mem_primeFactors.mp (Finset.mem_erase.mp hq).2).2.1) R.one_mem), ?_⟩
  exact (Finset.mul_prod_erase _ (fun p => root p - 1) hmem).symm

end Poly.Area
