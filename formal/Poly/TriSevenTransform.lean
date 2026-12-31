module

public import Poly.TriSevenOne

@[expose] public section

/-! Discrete Fourier inversion on the common rotation group.
A string of consecutive zero values of length at least the number
of allowed frequencies forces every value to be zero. -/
noncomputable section
namespace Poly.TriSeven
open Hepta Set Complex

variable {m : ℕ} {P : Set ℂ} {Q : Fin 4 → ℂ} {d z t v : ℂ}

def transform (hm : 0 < m) (F : ℂ → ℂ) (j : ℕ) : ℂ := ∑ g ∈ group hm, F g*g^j

theorem inversion (hm : 0 < m) (F : ℂ → ℂ) (hv : v^m = 1) :
    ∑ j ∈ Finset.range m, transform hm F j * v^j = (m : ℂ) * F v⁻¹ := by
  have hn := not_zero (unit_of hm hv)
  have hi := (mem_group hm).mpr (show (v⁻¹)^m = 1 by rw [inv_pow,hv,inv_one])
  simp only [transform,Finset.sum_mul,mul_assoc,← mul_pow]
  rw [Finset.sum_comm,Finset.sum_eq_single_of_mem v⁻¹ hi]
  · rw [inv_mul_cancel₀ hn]
    simp [mul_comm]
  intro g hg he
  have hh := geom_sum_mul (g*v) m
  rw [mul_pow,(mem_group hm).mp hg,hv,one_mul,sub_self] at hh
  have hh' : g*v ≠ 1 := fun e => he (eq_inv_of_mul_eq_one_left e)
  rw [← Finset.mul_sum,(mul_eq_zero.mp hh).resolve_right (sub_ne_zero.mpr hh'),mul_zero]

theorem spectral_zero {Z : Finset ℕ} (hm : 0 < m) (F : ℂ → ℂ)
    (hs : ∀ j ∈ Z, j < m) (hf : ∀ j < m, j ∉ Z → transform hm F j = 0)
    (hz : ∀ k < Z.card, F ((root m^(k+1))⁻¹) = 0) (hv : v^m = 1) : F v = 0 := by
  let r (i : ℕ) := root m^i
  let c (i : ℕ) := transform hm F i * r i
  have hr := root_primitive hm
  have hne (i : ℕ) : r i ≠ 0 := pow_ne_zero i (hr.ne_zero hm.ne')
  have he (k : ℕ) (hk : k < Z.card) : ∑ j ∈ Z, c j * r j ^ k = 0 := by
    have hi := inversion hm F (v := root m^(k+1)) (by rw [← pow_mul,mul_comm,pow_mul,hr.pow_eq_one,one_pow])
    rw [hz k hk,mul_zero] at hi
    refine Eq.trans ?_ hi
    refine Eq.trans ?_ (Finset.sum_subset (s₁ := Z) (fun j hj => Finset.mem_range.mpr (hs j hj)) ?_)
    · apply Finset.sum_congr rfl
      intro j _
      rw [show (root m^(k+1))^j = r j * r j ^ k by
        rw [← pow_mul,mul_comm,pow_mul,pow_succ']]
      exact mul_assoc _ _ _
    · intro j hj hj'
      rw [hf j (Finset.mem_range.mp hj) hj',zero_mul]
  let e := Z.equivFin.symm
  have hin : Function.Injective (fun i => r (e i)) := by
    intro i j he
    exact e.injective (Subtype.ext (hr.pow_inj (hs _ (e i).property) (hs _ (e j).property) he))
  have hc : (fun i => c (e i)) = (0 : Fin Z.card → ℂ) := by
    apply Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero hin
    intro k
    have hh := he k k.isLt
    rw [← Finset.sum_coe_sort] at hh
    exact (e.sum_comp (fun j : Z => c j * r j ^ k.val)).trans hh
  have hall (j : ℕ) (hj : j < m) : transform hm F j = 0 := by
    by_cases hz : j ∈ Z
    · have hh : c j = 0 := by
        simpa only [Equiv.apply_symm_apply,Pi.zero_apply] using congrFun hc (e.symm ⟨j,hz⟩)
      exact (mul_eq_zero.mp hh).resolve_right (hne j)
    exact hf j hj hz
  have hi := inversion hm F (v := v⁻¹) (by rw [inv_pow,hv,inv_one])
  rw [Finset.sum_eq_zero (fun j hj => by rw [hall j (Finset.mem_range.mp hj),zero_mul]),inv_inv] at hi
  exact (mul_eq_zero.mp hi.symm).resolve_left (by exact_mod_cast hm.ne')

def delta (P : Set ℂ) (z t g : ℂ) : ℂ :=
  (mark P (g*z) (g*t) : ℂ) - mark P (ω*(g*z)) (ω*(g*t))

namespace Single
variable (h : Single P Q d m)
include h

theorem supported (z : ℂ) (ht : t ≠ 0) (j : ℕ) (hj : j < m) (hn : j ∉ frequencies Q m) :
    transform h.positive (delta (shift d P) z t) j = 0 := by
  simp only [transform,delta,sub_mul,Finset.sum_sub_distrib,mul_left_comm ω]
  change power h.positive (shift d P) z t j - power h.positive (shift d P) (ω*z) (ω*t) j = 0
  by_cases hd : 3 ∣ j
  · have he := power_base h.positive h.third (shift d P) z t j
    have hw : ω^j = 1 := by
      obtain ⟨l,rfl⟩ := hd
      rw [pow_mul,omega_third.cube,one_pow]
    rw [hw,one_mul] at he
    exact sub_eq_zero.mpr he.symm
  · have hh : ∑ i, Q i ^ j ≠ 0 := fun e => hn (mem_frequencies.mpr ⟨hj,hd,e⟩)
    rw [h.zero z ht hd hh,h.zero _ (mul_ne_zero omega_third.ne ht) hd hh,sub_self]

theorem lock (z : ℂ) (ht : t ≠ 0)
    (hz : ∀ k < (frequencies Q m).card, delta (shift d P) z t ((root m^(k+1))⁻¹) = 0)
    (hv : v^m = 1) : mark (shift d P) (ω*(v*z)) (ω*(v*t)) = mark (shift d P) (v*z) (v*t) := by
  have he := spectral_zero h.positive (delta (shift d P) z t)
    (Z := frequencies Q m) (fun _ hj => (mem_frequencies.mp hj).1) (h.supported z ht) hz hv
  exact Int.cast_inj.mp (sub_eq_zero.mp he).symm

end Single
end Poly.TriSeven
