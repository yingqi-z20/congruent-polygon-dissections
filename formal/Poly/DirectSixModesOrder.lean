module

public import Poly.DirectSixLast

@[expose] public section

/-! Convert a six-term exceptional sum into an exact order constraint
for the character on the full cyclic angle group. -/

noncomputable section
namespace Poly.DirectSix
open Hepta Finset

namespace Modes

variable {m n j : ℕ} {u : Fin 6 → ℂ}

abbrev Exceptional (n : ℕ) : Prop :=
  ∀ x : Fin 6 → ℂ, (∀ i, IsOfFinOrder (x i)) → ∑ i, x i = 0 → ∑ i, x i ^ n ≠ 0 →
    5 ∣ n ∧ ∃ (e : Equiv.Perm (Fin 6)) (r : ℂ), ∀ i, x (e i) = r * root 30 ^ (exponents i)

abbrev Triangles : Prop :=
  ∀ {q : ℕ}, Odd q → ∀ x : Fin 6 → ℂ, (∀ i, x i ^ q = 1) → ∑ i, x i = 0 →
    3 ∣ q ∧ ∃ e : (Fin 2 × Fin 3) ≃ Fin 6, ∀ i j,
      x (e (i,j)) = x (e (i,0)) * root 3 ^ j.val

def period (u : Fin 6 → ℂ) := univ.lcm fun i => orderOf (u i)

theorem period_pos (hu : ∀ i, IsOfFinOrder (u i)) : 0 < period u :=
  Nat.pos_of_ne_zero (lcm_ne_zero_iff.mpr fun i _ => (hu i).orderOf_pos.ne')

theorem period_power (u : Fin 6 → ℂ) (i : Fin 6) : u i ^ period u = 1 :=
  orderOf_dvd_iff_pow_eq_one.mp (dvd_lcm (mem_univ i))

theorem pow_mod {z : ℂ} (hz : IsPrimitiveRoot z m) (hm : 0<m) {a b : ℕ} (h : z^a=z^b) :
    a % m = b % m := by
  rw [reduce_power hz.pow_eq_one a,reduce_power hz.pow_eq_one b] at h
  exact hz.pow_inj (Nat.mod_lt _ hm) (Nat.mod_lt _ hm) h

private theorem ratio_power (h0 : u 0 = 1) (e : Equiv.Perm (Fin 6)) (r : ℂ)
    (he : ∀ i, u (e i) ^ j = r * root 30 ^ exponents i) (d : ℕ) :
    (∀ i, (u i ^ j) ^ d = 1) ↔ 30 ∣ d := by
  have hζ := root_primitive (by decide : 0<30)
  constructor
  · intro h
    apply hζ.dvd_of_pow_eq_one
    have hxy : u (e 0) ^ j = u (e 4) ^ j * root 30 := by
      rw [he,he, show exponents 0 = 6 by decide,show exponents 4 = 5 by decide,
        pow_succ _ 5,mul_assoc]
    have ht := h (e 0)
    rwa [hxy,mul_pow,h,one_mul] at ht
  intro hd i
  have hx : ∀ k, (root 30 ^ k) ^ d = 1 := fun k =>
    orderOf_dvd_iff_pow_eq_one.mp
      ((orderOf_dvd_iff_pow_eq_one.mpr (root_pow_n (by decide : 0<30) k)).trans hd)
  have h (k) : (u (e k)^j)^d = r^d := by rw [he,mul_pow,hx,mul_one]
  have ht := h (e.symm 0)
  rw [Equiv.apply_symm_apply,h0,one_pow,one_pow] at ht
  simpa [← ht] using h (e.symm i)

theorem exact_order (hu : ∀ i, IsOfFinOrder (u i)) (h0 : u 0 = 1)
    (e : Equiv.Perm (Fin 6)) (r : ℂ)
    (he : ∀ i, u (e i) ^ j = r * root 30 ^ exponents i) :
    IsPrimitiveRoot (root (period u) ^ j) 30 := by
  have hp := root_primitive (period_pos hu)
  have h (d) : orderOf (root (period u) ^ j) ∣ d ↔ 30 ∣ d := by
    rw [orderOf_dvd_iff_pow_eq_one,← pow_mul,← orderOf_dvd_iff_pow_eq_one,
      ← hp.eq_orderOf,← ratio_power h0 e r he d]
    simp only [period,Finset.lcm_dvd_iff,mem_univ,forall_const,orderOf_dvd_iff_pow_eq_one,pow_mul]
  exact IsPrimitiveRoot.iff_orderOf.mpr
    (Nat.dvd_antisymm ((h 30).mpr dvd_rfl) ((h _).mp dvd_rfl))

theorem good_order (hE : Exceptional n) (hu : ∀ i, IsOfFinOrder (u i)) (h0 : u 0 = 1)
    (hgood : ∑ i, u i ^ (n*j) ≠ 0) (hzero : ∑ i, u i ^ j = 0) :
    5∣n ∧ IsPrimitiveRoot (root (period u)^j) 30 ∧
      ∃ (e : Equiv.Perm (Fin 6)) (r : ℂ), ∀ i, u (e i)^j = r * root 30 ^ exponents i := by
  have hx (i) : IsOfFinOrder (u i ^ j) := isOfFinOrder_pow.mpr (.inl (hu i))
  have hnz : ∑ i, (u i ^ j) ^ n ≠ 0 := by
    simpa only [← pow_mul,mul_comm j] using hgood
  obtain ⟨h5,e,r,he⟩ := hE _ hx hzero hnz
  exact ⟨h5,exact_order hu h0 e r he,e,r,he⟩

end Modes
end Poly.DirectSix
