module

public import Poly.TriSevenCenter

@[expose] public section

/-! First moments of finite rotation orbits. At a boundary point we
rotate the probe together with the point, so the same sum applies. -/
noncomputable section
namespace Poly.TriSeven
open Hepta Set Complex
open scoped ComplexConjugate

variable {m : ℕ} {P V : Set ℂ} {v z t : ℂ}

def group (hm : 0 < m) : Finset ℂ := (crown_finite hm).toFinset

@[simp] theorem mem_group (hm : 0 < m) : v ∈ group hm ↔ v^m = 1 := by
  simp [group,crown]

theorem unit_of (hm : 0 < m) (hv : v^m = 1) : ‖v‖ = 1 :=
  norm_eq_one_of_pow_eq_one hv hm.ne'

def cloud (hm : 0 < m) (P : Set ℂ) (z t : ℂ) : Finset ℂ :=
  (group hm).filter fun g => mark P (g*z) (g*t) = 1

@[simp] theorem mem_cloud (hm : 0 < m) :
    v ∈ cloud hm P z t ↔ v^m = 1 ∧ mark P (v*z) (v*t) = 1 := by
  simp [cloud]

theorem one_mem (hm : 0 < m) (h : mark P z t = 1) : 1 ∈ cloud hm P z t := by
  simp [h]

def moment (hm : 0 < m) (P : Set ℂ) (z t : ℂ) : ℂ :=
  ∑ g ∈ group hm, (mark P (g*z) (g*t) : ℂ)*(g*z)

theorem moment_cloud (hm : 0 < m) (P : Set ℂ) (z t : ℂ) :
    moment hm P z t = ∑ g ∈ cloud hm P z t, g*z := by
  rw [moment,cloud,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro g _
  split
  next h => rw [h,Int.cast_one,one_mul]
  next h =>
    have hn : mark P (g*z) (g*t) = 0 := by
      have := mark_nonneg P (g*z) (g*t)
      have := mark_le P (g*z) (g*t)
      omega
    rw [hn,Int.cast_zero,zero_mul]

theorem moment_rot (hm : 0 < m) (hv : v^m = 1) (P : Set ℂ) (z t : ℂ) :
    moment hm (rot v P) z t = v * moment hm P z t := by
  have hu := unit_of hm hv
  rw [moment,moment,Finset.mul_sum]
  symm
  apply Finset.sum_bijective (Equiv.mulLeft₀ v (not_zero hu)) (Equiv.mulLeft₀ v _).bijective
  · intro g
    simp [mul_pow,hv]
  intro g _
  simp only [Equiv.mulLeft₀_apply,mul_assoc,mark_rot hu]
  ring

theorem moment_add {ι : Type*} [Fintype ι] {A : ι → Set ℂ}
    (hm : 0 < m) (ht : Tiling V A) (hp : ∀ i, Region (A i)) (z : ℂ) (hd : t ≠ 0) :
    moment hm V z t = ∑ i, moment hm (A i) z t := by
  unfold moment
  rw [Finset.sum_comm (s := Finset.univ)]
  apply Finset.sum_congr rfl
  intro g hg
  rw [← Finset.sum_mul,← Int.cast_sum,mark_sum ht hp (g*z)
    (mul_ne_zero (not_zero (unit_of hm ((mem_group hm).mp hg))) hd)]

theorem Center.zero (h : Center P V) (hm : 0 < m) (hw : ω^m = 1) (z : ℂ) (hd : t ≠ 0) :
    moment hm V z t = 0 := by
  have he : ω * moment hm V z t = moment hm V z t := by
    rw [moment,Finset.mul_sum]
    apply Finset.sum_bijective (Equiv.mulLeft₀ ω omega_third.ne) (Equiv.mulLeft₀ ω _).bijective
    · intro g
      simp [mul_pow,hw]
    intro g hg
    have hu := unit_of hm ((mem_group hm).mp hg)
    simp only [Equiv.mulLeft₀_apply,mul_assoc,h.invariant omega_third _ (mul_ne_zero (not_zero hu) hd)]
    ring
  exact (mul_eq_zero.mp (show (ω-1)*moment hm V z t = 0 by rw [sub_mul,one_mul,he,sub_self])).resolve_left
    (sub_ne_zero.mpr omega_third.ne_one)

theorem moment_raise (hm : 0 < m) (hp : Region P) (hz : mark P z t = 1)
    (he : moment hm P z t = 0) (hv : v ≠ 0) :
    ∃ x ∈ P, normSq z < normSq (x+v) := by
  by_contra! h
  have hn (g : ℂ) (hg : g ∈ cloud hm P z t) : (g*z*conj v).re < 0 := by
    obtain ⟨hu,hh⟩ := (mem_cloud hm).mp hg
    have h₁ := h _ (mark_mem hp hh)
    rw [normSq_add,rot_norm (unit_of hm hu)] at h₁
    linarith [normSq_pos.mpr hv]
  have hsum := Finset.sum_neg hn ⟨1,one_mem hm hz⟩
  rw [← re_sum,← Finset.sum_mul,← moment_cloud,he,zero_mul,zero_re] at hsum
  exact lt_irrefl _ hsum

end Poly.TriSeven
