module

public import Poly.SignedRouteBase
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

@[expose] public section

/-! Bounds for short chords, and a telescoping expression for a full
translation as a sum of chords in an arc of angle π/3. -/

noncomputable section
namespace Poly.Signed.Flow.Graph.SmallSteps
open Hepta Complex

variable {n p q h : ℕ} {t ρ : ℝ}

def idx (G : Graph n p q) (i : ℕ) : Fin n :=
  ⟨i % n, Nat.mod_lt _ (by have := G.hn; omega)⟩

def v (G : Graph n p q) (i : ℕ) : ℂ := G.step (idx G i)

theorem v_eq (G : Graph n p q) (i : ℕ) : v G i = G.s * root n ^ i := by
  simp only [v,step,rot,idx,Boards.Mesh.power_mod (show 0 < n by have := G.hn; omega)]

def chord (G : Graph n p q) (s i : ℕ) : ℂ := v G i - v G (i+s)

theorem chord_eq (G : Graph n p q) (hs : G.s = (t:ℂ)) (hd : h ∣ n) (i : ℕ) :
    chord G (n/h) i = root n ^ i * basis t h := by
  rw [chord, v_eq, v_eq, pow_add, root_divides (by have := G.hn; omega) hd, hs, basis]
  ring

theorem root_four : root 4 = I := by
  have h : root 4^2 = I^2 := by
    rw [I_sq]
    exact Boards.Mesh.half_power (by decide) (by decide)
  apply (sq_eq_sq_iff_eq_or_eq_neg.mp h).resolve_right
  intro he
  have hp := sec_root_im_pos (n := 4) (by decide)
  norm_num [he] at hp

theorem root_six : root 6 - root 6 ^ 2 = 1 := by
  have h : root 6 ^ 3 = -1 := Boards.Mesh.half_power (by decide) (by decide)
  have hn : root 6 + 1 ≠ 0 := by
    intro he
    have hp := sec_root_im_pos (n := 6) (by decide)
    norm_num [eq_neg_of_add_eq_zero_left he] at hp
  apply mul_right_cancel₀ hn
  linear_combination -h

theorem threshold (ht : 0 < t) (hr : 0 < ρ) :
    ∃ H : ℕ, ∀ h : ℕ, H ≤ h → t * Hepta.step h ≤ ρ/100 := by
  obtain ⟨H, hH⟩ := exists_nat_gt (t * (2*Real.pi) / (ρ/100))
  refine ⟨H, fun h hh => ?_⟩
  have hb := hH.trans_le (Nat.cast_le.mpr hh)
  have hh' : (0:ℝ) < h := lt_trans (by positivity) hb
  rw [Hepta.step, ← mul_div_assoc, div_le_iff₀ hh', mul_comm (ρ/100)]
  exact ((div_lt_iff₀ (by positivity)).mp hb).le

theorem close (G : Graph n p q) (hs : G.s = (t:ℂ)) (ht : 0 < t) (hd : h ∣ n)
    (hh : t * Hepta.step h ≤ ρ/100) {k : ℕ} (hk : k ≤ n/h) :
    ‖v G 0 - v G k‖ ≤ ρ/100 := by
  have hn : 0 < n := by have := G.hn; omega
  have hb : (k:ℝ) * Hepta.step n ≤ Hepta.step h := by
    have hp : 0 ≤ Hepta.step n := by unfold Hepta.step; positivity
    refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) hp).trans_eq ?_
    obtain ⟨d,rfl⟩ := hd
    have hh' := Nat.pos_of_mul_pos_right hn
    have hd' := Nat.pos_of_mul_pos_left hn
    rw [Nat.mul_div_cancel_left _ hh', Hepta.step, Hepta.step, Nat.cast_mul]
    field_simp
  have he : v G 0 - v G k = (t:ℂ) * (1 - root n ^ k) := by
    rw [v_eq, v_eq, hs, mul_sub, pow_zero]
  rw [he, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht, norm_sub_rev,
    root_pow, cis, mul_comm _ I]
  refine (mul_le_mul_of_nonneg_left Real.norm_exp_I_mul_ofReal_sub_one_le ht.le).trans ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (by unfold Hepta.step; positivity)]
  exact (mul_le_mul_of_nonneg_left hb ht.le).trans hh

theorem chord_norm (G : Graph n p q) (hs : G.s = (t:ℂ)) (ht : 0 < t) (hd : h ∣ n)
    (hh : t * Hepta.step h ≤ ρ/100) (i : ℕ) : ‖chord G (n/h) i‖ ≤ ρ/100 := by
  have h0 : ‖chord G (n/h) 0‖ ≤ ρ/100 := by
    rw [chord,Nat.zero_add]
    exact close G hs ht hd hh le_rfl
  simpa only [chord_eq G hs hd, norm_mul, norm_pow, root, cis_norm, one_pow] using h0

/-- Starting at index i, take k successive chords of stride s. -/
def arc (G : Graph n p q) (s i : ℕ) : ℕ → List ℂ
  | 0 => []
  | k+1 => chord G s i :: arc G s (i+s) k

theorem arc_sum (G : Graph n p q) (s i k : ℕ) :
    (arc G s i k).sum = v G i - v G (i+k*s) := by
  induction k generalizing i with
  | zero => simp [arc]
  | succ k ih =>
    rw [arc, List.sum_cons, ih, chord, Nat.succ_mul, show i + (k*s+s) = i+s+k*s by omega]
    abel

theorem arc_word (G : Graph n p q) (hd : h ∣ n) (hh : 6 ∣ h) (i : Fin n) :
    (arc G (n/h) (i.val + h/6*(n/h)) (h/6)).sum = G.step i := by
  have hn : 0 < n := by have := G.hn; omega
  have h6 : h/6*(n/h) = n/6 := by
    apply Nat.eq_of_mul_eq_mul_right (show 0 < 6 by decide)
    rw [Nat.div_mul_cancel (hh.trans hd), Nat.mul_right_comm, Nat.div_mul_cancel hh,
      Nat.mul_div_cancel' hd]
  rw [arc_sum, v_eq, v_eq, h6, step, rot]
  simp only [pow_add, root_divides hn (hh.trans hd)]
  linear_combination G.s * root n ^ i.val * root_six

end Poly.Signed.Flow.Graph.SmallSteps
