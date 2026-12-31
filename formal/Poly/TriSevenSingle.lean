module

public import Poly.TriSevenOneCorner
public import Poly.TriSevenTransform

@[expose] public section

/-! The common-offset exclusion. For the inward probe at the negative
half-gap, the forbidden arc contains a long enough string of roots for
the Vandermonde argument. The resulting rotated probe is covered twice. -/
noncomputable section
namespace Poly.TriSeven
open Hepta Complex
open scoped Real

namespace Single
variable {n s m : ℕ} {P : Set ℂ} {Q : Fin 4 → ℂ} {d z t u : ℂ}

theorem forbidden (h : Single P Q d m) (hz : C ω z < -L d/2) (t : ℂ) :
    mark (shift d P) z t = 0 ∧ mark (shift d P) (ω*z) (ω*t) = 0 := by
  have hn : z ∉ shift d P := fun he => hz.not_ge (h.limits he).2
  have hn' : ω*z ∉ shift d P := by
    intro he
    have hh := (h.limits he).1
    rw [Third.B_rot] at hh
    exact hz.not_ge hh
  exact ⟨mark_absent h.region hn _,mark_absent h.region hn' _⟩

theorem arc (h : Single P Q d (3*n)) (hn : 0 < n) {ρ : ℝ} (hr : 0 < ρ)
    (he : ρ * cap (angle n s) = L d) (t : ℂ) {k : ℕ} (hk : s+(k+1) < n) :
    delta (shift d P) (point ρ (-(angle n s))) t ((root (3*n)^(k+1))⁻¹) = 0 := by
  let β := angle n s
  let θ := ((k+1:ℕ):ℝ)*step (3*n) + β
  have ha : β < θ := lt_add_of_pos_left _ (mul_pos (by positivity) (step_pos hn))
  have hb : θ < 2*π/3-β := by
    have hh := mul_lt_mul_of_pos_right
      (show (s:ℝ)+((k+1:ℕ):ℝ) < (n:ℝ) by exact_mod_cast hk) (step_pos hn)
    unfold θ β angle
    linarith [n_step hn]
  have hc := mul_lt_mul_of_pos_left (cap_lt (angle_low hn s) ha hb) hr
  have hh : C ω ((root (3*n)^(k+1))⁻¹ * point ρ (-β)) < -L d/2 := by
    rw [root_pow,inv_cis,point_rotate,point_C,show -(-(((k+1:ℕ):ℝ)*step (3*n)) + -β) = θ by
      unfold θ; ring]
    change ρ*cap β = L d at he
    change ρ*cap β < ρ*cap θ at hc
    linarith
  obtain ⟨h₁,h₂⟩ := h.forbidden hh (((root (3*n)^(k+1))⁻¹)*t)
  change delta _ (point ρ (-β)) _ _ = _
  rw [delta,h₁,h₂,sub_self]

theorem three (h : Single P Q d m) (ht : t ≠ 0) (hp : mark (shift d P) z t = 1)
    (hz : ∀ k < (frequencies Q m).card, delta (shift d P) z t ((root m^(k+1))⁻¹) = 0)
    (hu : u^3 = 1) : mark (shift d P) (u*z) (u*t) = 1 := by
  by_cases he : u = 1
  · rwa [he,one_mul,one_mul]
  have h₁ := h.lock z ht hz (one_pow m : (1:ℂ)^m = 1)
  rw [one_mul,one_mul,hp] at h₁
  have h₂ := h.lock z ht hz h.third
  rw [← mul_assoc,← mul_assoc,← pow_two,h₁] at h₂
  rcases (show Third u from ⟨hu,he⟩).cases with rfl|rfl
  · exact h₁
  · exact h₂
theorem overlap (h : Single P Q d m) (hz : z ≠ 0)
    (h₁ : mark (shift d P) z (-z) = 1) (h₂ : mark (shift d P) t (-t) = 1)
    {i j : Fin 4} (he : Q i*z = Q j*t) : i = j := by
  apply h.unique (mul_ne_zero (h.ne i) (neg_ne_zero.mpr hz)) (z := Q i*z)
  · rw [copies,mark_rot (h.unit i),h₁]
  · rw [copies,mul_neg,he,← mul_neg,mark_rot (h.unit j),h₂]

theorem contradiction (h : Single P Q d (3*n)) (hn : 0 < n) : False := by
  obtain ⟨R,hr,s,hs,hc,⟨i,j,hij,hij'⟩,hg⟩ := h.gap hn
  obtain ⟨ρ,hρ,he,hx⟩ := h.radius hn hr hs hg
  obtain ⟨h₁,h₂⟩ := h.points (angle_low hn s) (angle_high hn hs) hρ he hx
  let v := Q i*root (3*n)^s / Q j
  have hv : v^3 = 1 := by
    unfold v
    rw [div_pow,hij',div_self (pow_ne_zero _ (h.ne j))]
  have hw : Q j*v = Q i*root (3*n)^s := mul_div_cancel₀ _ (h.ne j)
  have h₃ := h.three (neg_ne_zero.mpr (point_ne hρ _)) h₂
    (fun k hk => h.arc hn hρ he _ (by omega : s+(k+1) < n)) hv
  rw [mul_neg] at h₃
  apply hij
  apply h.overlap (point_ne hρ _) h₁ h₃
  rw [← mul_assoc (Q j),hw,mul_assoc,root_pow,point_rotate]
  rw [show (s:ℝ)*step (3*n) + -angle n s = angle n s by unfold angle; ring]

end Single

theorem centered_one {m : ℕ} {P : Set ℂ} {Q : Fin 4 → ℂ} {d : ℂ}
    (hm : 0 < m) (hq : ∀ i, Q i^m = 1) (ht : ∑ i, Q i ≠ 0)
    (hp : Region P) (h₁ : 1 ∈ P) :
    ¬ Tiling T (seven P (fun i => rot (Q i) (shift d P))) := by
  intro hs
  have hh : Single P Q d (3*m) := by
    refine ⟨hp,h₁,hs,by omega,?_,?_,ht⟩
    · rw [pow_mul,omega_third.cube,one_pow]
    · intro i
      rw [mul_comm 3 m,pow_mul,hq,one_pow]
  exact hh.contradiction hm

end Poly.TriSeven
