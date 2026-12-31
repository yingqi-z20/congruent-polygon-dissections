module

public import Poly.TriSevenPower
public import Poly.TriSevenCone

@[expose] public section

/-! Common-offset case. All probes in the shifted tile have zero
first moment and orbit multiplicity divisible by three. -/
noncomputable section
namespace Poly.TriSeven
open Hepta Set Complex

abbrev copies (P : Set ℂ) (Q : Fin 4 → ℂ) (d : ℂ) (i : Fin 4) := rot (Q i) (shift d P)
def band (P : Set ℂ) (Q : Fin 4 → ℂ) (d : ℂ) := ⋃ i, copies P Q d i

structure Single (P : Set ℂ) (Q : Fin 4 → ℂ) (d : ℂ) (m : ℕ) : Prop where
  reg : Region P
  corner : 1 ∈ P
  tiling : Tiling T (seven P (copies P Q d))
  positive : 0 < m
  third : ω^m = 1
  roots : ∀ i, Q i ^ m = 1
  total : ∑ i, Q i ≠ 0

def frequencies (Q : Fin 4 → ℂ) (m : ℕ) : Finset ℕ :=
  (Finset.range m).filter fun j => ¬ 3 ∣ j ∧ ∑ i, Q i ^ j = 0

@[simp] theorem mem_frequencies {Q : Fin 4 → ℂ} {m j : ℕ} :
    j ∈ frequencies Q m ↔ j < m ∧ ¬ 3 ∣ j ∧ ∑ i, Q i ^ j = 0 := by simp [frequencies]

namespace Single
variable {m : ℕ} {P : Set ℂ} {Q : Fin 4 → ℂ} {d z t : ℂ} (h : Single P Q d m)
include h

theorem unit (i : Fin 4) : ‖Q i‖ = 1 := unit_of h.positive (h.roots i)
theorem ne (i : Fin 4) : Q i ≠ 0 := not_zero (h.unit i)
theorem region : Region (shift d P) := shift_region d h.reg
theorem regions (i : Fin 4) : Region (copies P Q d i) := rot_region (h.unit i) h.region
theorem core : Center P (band P Q d) := center h.reg h.corner h.regions h.tiling
theorem tile : Tiling (band P Q d) (copies P Q d) := extras_tile h.tiling
theorem inside (i : Fin 4) (hz : z ∈ shift d P) : Q i*z ∈ T :=
  h.core.inside (h.tile.sub i (rotated _ hz))

theorem unique {i j : Fin 4} (ht : t ≠ 0) (hi : mark (copies P Q d i) z t = 1)
    (hj : mark (copies P Q d j) z t = 1) : i = j := by
  by_contra hn
  have he := mark_sum h.tile h.regions z ht
  have hle := Finset.sum_le_sum_of_subset_of_nonneg
    (s := {i,j}) (t := Finset.univ) (f := fun k => mark (copies P Q d k) z t)
    (Finset.subset_univ _) (fun _ _ _ => mark_nonneg _ _ _)
  rw [he,Finset.sum_pair hn,hi,hj] at hle
  have := mark_le (band P Q d) z t
  omega

theorem injective : Function.Injective Q := by
  intro i j he
  obtain ⟨t,ht,hz⟩ := mark_of_mem h.region (shifted d h.corner)
  have hi : mark (copies P Q d i) (Q i*(1+d)) (Q i*t) = 1 := by
    rw [copies,mark_rot (h.unit i),hz]
  exact h.unique (mul_ne_zero (h.ne i) ht) hi (by rwa [copies,← he])

theorem product (z : ℂ) (ht : t ≠ 0) (j : ℕ) :
    power h.positive (band P Q d) z t j = (∑ i, Q i ^ j)*power h.positive (shift d P) z t j := by
  rw [power_add h.positive h.tile h.regions z ht,Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => power_rot h.positive (h.roots i) _ _ _ _

theorem zero (z : ℂ) (ht : t ≠ 0) {j : ℕ} (hj : ¬ 3 ∣ j) (hn : ∑ i, Q i ^ j ≠ 0) :
    power h.positive (shift d P) z t j = 0 := by
  have he := h.core.power_zero h.positive h.third z ht hj
  rw [h.product z ht] at he
  exact (mul_eq_zero.mp he).resolve_left hn

theorem first (z : ℂ) (ht : t ≠ 0) : ∑ g ∈ cloud h.positive (shift d P) z t, g = 0 := by
  have he := h.zero z ht (by decide : ¬ 3 ∣ 1) (by simpa using h.total)
  simpa only [power_cloud,pow_one] using he

theorem count (z : ℂ) (ht : t ≠ 0) : 3 ∣ (cloud h.positive (shift d P) z t).card := by
  have he := h.product z ht 0
  simp only [power_zero,pow_zero,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,mul_one] at he
  have hn : (cloud h.positive (band P Q d) z t).card =
      4*(cloud h.positive (shift d P) z t).card := by exact_mod_cast he
  have hh := h.core.dvd_cloud h.positive h.third z ht
  rw [hn] at hh
  omega

theorem above (hz : z ∈ shift d P) : ∃ x ∈ shift d P, normSq x = normSq z ∧ 0 ≤ x.re := by
  obtain ⟨t,ht,hh⟩ := mark_of_mem h.region hz
  by_contra! hs
  have hn (g : ℂ) (hg : g ∈ cloud h.positive (shift d P) z t) : (g*z).re < 0 := by
    obtain ⟨hu,hg⟩ := (mem_cloud h.positive).mp hg
    exact hs _ (mark_mem h.region hg) (rot_norm (unit_of h.positive hu) _)
  have he := Finset.sum_neg hn ⟨1,one_mem h.positive hh⟩
  rw [← re_sum,← Finset.sum_mul,h.first z ht,zero_mul,zero_re] at he
  exact lt_irrefl _ he

end Single
end Poly.TriSeven
