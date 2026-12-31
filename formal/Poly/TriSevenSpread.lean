module

public import Poly.TriSevenGap
public import Poly.TriSevenPolar

@[expose] public section

/-! From the extreme representative, the half-gap β gives a strict
lower bound on the real part of the two forced incidence points. -/
noncomputable section
namespace Poly.TriSeven
open Hepta Real

variable {n s : ℕ} {P : Set ℂ} {Q : Fin 4 → ℂ} {d : ℂ} {R : Fin 4 → ℕ}

def angle (n s : ℕ) := (s:ℝ)*step (3*n)/2

theorem angle_low (hn : 0 < n) (s : ℕ) : 0 ≤ angle n s := by
  have := step_pos hn
  unfold angle
  positivity

theorem angle_high (hn : 0 < n) (hs : 4*s ≤ n) : angle n s ≤ π/12 := by
  have he := mul_le_mul_of_nonneg_right
    (show 4*(s:ℝ) ≤ (n:ℝ) by exact_mod_cast hs) (step_pos hn).le
  unfold angle
  linarith [n_step hn]

theorem spread_angles (hn : 0 < n) {k : ℕ} (hk : k < n)
    (he : 2*k+3*s ≤ 2*(n/2) ∨ 2*(n/2)+3*s ≤ 2*k) :
    let θ := ((k:ℝ) - ((n/2:ℕ):ℝ))*step (3*n)
    |θ| ≤ π/3 ∧ 3*angle n s ≤ |θ| := by
  let t := step (3*n)
  have ht : 0 ≤ t := (step_pos hn).le
  have hh : (n:ℝ)*t = 2*π/3 := n_step hn
  have h₁ : 2*((n/2:ℕ):ℝ) ≤ (n:ℝ) := by exact_mod_cast (show 2*(n/2) ≤ n by omega)
  have h₂ : 2*(k:ℝ) ≤ (n:ℝ)+2*((n/2:ℕ):ℝ) := by
    exact_mod_cast (show 2*k ≤ n+2*(n/2) by omega)
  change |((k:ℝ) - ((n/2:ℕ):ℝ))*t| ≤ π/3 ∧
    3*((s:ℝ)*t/2) ≤ |((k:ℝ) - ((n/2:ℕ):ℝ))*t|
  constructor
  · rw [abs_le]
    constructor
    · linarith [mul_le_mul_of_nonneg_right h₁ ht,mul_nonneg (Nat.cast_nonneg (α := ℝ) k) ht]
    · linarith [mul_le_mul_of_nonneg_right h₂ ht]
  · rw [le_abs]
    rcases he with he|he
    · have h : 2*(k:ℝ)+3*s ≤ 2*((n/2:ℕ):ℝ) := by exact_mod_cast he
      exact Or.inr (by linarith [mul_le_mul_of_nonneg_right h ht])
    · have h : 2*((n/2:ℕ):ℝ)+3*s ≤ 2*(k:ℝ) := by exact_mod_cast he
      exact Or.inl (by linarith [mul_le_mul_of_nonneg_right h ht])

namespace Single
variable (h : Single P Q d (3*n))
include h

theorem spread (hn : 0 < n) (hr : Represents Q n R)
    (he : ∃ i, 2*R i+3*s ≤ 2*(n/2) ∨ 2*(n/2)+3*s ≤ 2*R i) :
    L d * cap (3*angle n s) ≤ 1 := by
  obtain ⟨i,hi⟩ := he
  let θ := ((R i:ℝ) - ((n/2:ℕ):ℝ))*step (3*n)
  have hh : (cis θ)^3 = Q i ^ 3 := by
    have hn' := not_zero (unit_of h.positive (root_pow_n h.positive (n/2)))
    apply mul_right_cancel₀ (pow_ne_zero 3 hn')
    rw [← mul_pow,← mul_pow,(hr i).2,root_pow,root_pow,← cis_add]
    rw [show θ + ((n/2:ℕ):ℝ)*step (3*n) = (R i:ℝ)*step (3*n) by unfold θ; ring]
  have hz : point (L d) θ ∈ T := by
    rw [point,mul_comm,h.real]
    exact cube_same (h.ne i) hh (h.inside i (shifted d h.corner))
  obtain ⟨hθ,ht⟩ := spread_angles hn (hr i).1 hi
  have hl := cap_le hθ ht (mul_nonneg (by norm_num) (angle_low hn s))
  exact (mul_le_mul_of_nonneg_left hl h.pos.le).trans (cap_point hz)

theorem radius (hn : 0 < n) (hr : Represents Q n R) (hs : 4*s ≤ n)
    (he : ∃ i, 2*R i+3*s ≤ 2*(n/2) ∨ 2*(n/2)+3*s ≤ 2*R i) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ*cap (angle n s) = L d ∧ L d < ρ*cos (angle n s) + (1-L d) := by
  have ha := angle_low hn s
  have hb := angle_high hn hs
  have hc : 0 < cap (angle n s) := by linarith [cap_ge ha (by linarith [pi_pos])]
  have hp := div_pos h.pos hc
  have hh := div_mul_cancel₀ (L d) hc.ne'
  exact ⟨_,hp,hh,radius_estimate ha hb h.pos h.lt (h.spread hn hr he) hp hh⟩

end Single
end Poly.TriSeven
