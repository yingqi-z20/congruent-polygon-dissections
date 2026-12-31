module

public import Poly.SignedRouteBase

@[expose] public section

/-! Every residue class of step labels approximates the full circle
uniformly as n increases through multiples of the modulus. -/

noncomputable section
namespace Poly.Signed.Flow.Graph
open Hepta Complex
open scoped Real

private theorem mesh_angle {k : ℕ} [NeZero k] (c : Fin k) {a θ : ℝ}
    (ha : 0 < a) (hθ : 0 ≤ θ) :
    ∃ j : ℕ, |((c.val+k*j : ℕ) : ℝ)*a-θ| ≤ (k:ℝ)*a := by
  have hk : 0 < (k:ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  have hs := mul_pos hk ha
  have hc : (c.val:ℝ)*a ≤ (k:ℝ)*a :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast c.isLt.le) ha.le
  let j := ⌊θ/((k:ℝ)*a)⌋₊
  have h₁ : (j:ℝ)*((k:ℝ)*a) ≤ θ :=
    (le_div_iff₀ hs).mp (Nat.floor_le (div_nonneg hθ hs.le))
  have h₂ : θ < ((j:ℝ)+1)*((k:ℝ)*a) :=
    (div_lt_iff₀ hs).mp (Nat.lt_floor_add_one _)
  refine ⟨j,?_⟩
  push_cast
  rw [abs_le]
  constructor <;> linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) c.val) ha.le]

private theorem angle_error (t ε : ℝ) (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x y : ℝ, |x-y| < δ →
      ‖(t:ℂ)*cis x-(t:ℂ)*cis y‖ ≤ ε := by
  have hc : ContinuousAt (fun z : ℝ => (t:ℂ)*cis z) 0 := by
    unfold cis
    fun_prop
  obtain ⟨δ,hδ,h⟩ := Metric.continuousAt_iff.mp hc ε he
  refine ⟨δ,hδ,fun x y hxy => ?_⟩
  have h' := h (x := x-y) (by rwa [Real.dist_eq,sub_zero])
  rw [dist_eq_norm] at h'
  have heq : (t:ℂ)*cis x-(t:ℂ)*cis y =
      ((t:ℂ)*cis (x-y)-(t:ℂ)*cis 0)*cis y := by
    rw [sub_mul,mul_assoc,mul_assoc,← cis_add,← cis_add,sub_add_cancel,zero_add]
  rw [heq,norm_mul,cis_norm,mul_one]
  exact h'.le

theorem dense_steps {k : ℕ} [NeZero k] {t ε : ℝ} (_ht : 0 < t) (he : 0 < ε) :
    ∃ N : ℕ, ∀ {n p q : ℕ}, N ≤ n → ∀ (G : Graph n p q), G.s = (t:ℂ) → k ∣ n →
      ∀ (c : Fin k) (z : ℂ), ‖z‖ = t →
        ∃ i : Fin n, residue i = c ∧ ‖G.step i-z‖ ≤ ε := by
  obtain ⟨δ,hδ,h⟩ := angle_error t ε he
  obtain ⟨N,hN⟩ := exists_nat_gt ((k:ℝ)*(2*π)/δ)
  refine ⟨N,?_⟩
  intro n p q hNn G hs hk c z hz
  have hn : 0 < n := lt_of_lt_of_le (by decide) G.hn
  have hn' := Nat.cast_pos (α := ℝ) |>.mpr hn
  have ha : 0 < Hepta.step n := div_pos (mul_pos zero_lt_two Real.pi_pos) hn'
  have hm : (k:ℝ)*Hepta.step n < δ := by
    rw [Hepta.step,← mul_div_assoc,div_lt_iff₀ hn',mul_comm δ]
    exact (div_lt_iff₀ hδ).mp (hN.trans_le (Nat.cast_le.mpr hNn))
  let θ := z.arg + 2*π
  have hθ : 0 ≤ θ := by unfold θ; linarith [neg_pi_lt_arg z,Real.pi_pos]
  obtain ⟨j,hj⟩ := mesh_angle c ha hθ
  let r := c.val+k*j
  let i : Fin n := ⟨r%n,Nat.mod_lt r hn⟩
  refine ⟨i,Fin.ext ?_,?_⟩
  · change (c.val+k*j)%n%k = c.val
    rw [Nat.mod_mod_of_dvd _ hk,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt c.isLt]
  have hz' : (t:ℂ)*cis θ = z := by
    have h₀ : cis (2*π) = 1 := by simp [cis]
    rw [show θ = z.arg + 2*π from rfl,cis_add,h₀,mul_one,← hz]
    exact norm_mul_exp_arg_mul_I z
  change ‖G.s*root n^(r%n)-z‖ ≤ ε
  rw [hs,Boards.Mesh.power_mod hn,root_pow,← hz']
  exact h _ _ (hj.trans_lt hm)

end Poly.Signed.Flow.Graph
