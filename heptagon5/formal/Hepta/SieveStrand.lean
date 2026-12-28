module
public import Hepta.SieveLift

@[expose] public section
noncomputable section
namespace Hepta.Diagram
open Complex Jet
open scoped ComplexConjugate

open Function Matrix Module Finset
variable {g : Fin 5 → Placement} {m : ℕ} [NeZero m] (D : Diagram g m) {L : Layout 7}
variable {I K : Type} [Fintype I] [Fintype K]

theorem fixed_recurrence (a : ℂ →+ ℂ) (W : Deck m → Ser)
    (hW : D.matrix.map (Jet.eval a) *ᵥ W = 0) (v) (n : ℕ) :
    (∑ i, ∑ k ∈ range (n+1), D.valAt a i v ^ k / (Nat.factorial k : ℂ) *
      PowerSeries.coeff (n-k) (W (D.perm i v))) = 0 := by
  classical
  have hs : (∑ i, PowerSeries.rescale (D.valAt a i v) (PowerSeries.exp ℂ) * W (D.perm i v)) = 0 := by
    have hy := congrFun hW v
    simp only [mulVec,dotProduct,matrix,Matrix.of_apply,Matrix.map_apply,map_sum,
      apply_ite (Jet.eval a),eval_X,map_zero,sum_mul,ite_mul,zero_mul] at hy
    rw [sum_comm] at hy
    simpa [valAt] using hy
  have he := congrArg (PowerSeries.coeff n) hs
  rw [map_zero,map_sum] at he
  apply Eq.trans _ he
  refine sum_congr rfl fun i _ => ?_
  rw [PowerSeries.coeff_mul,Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine sum_congr rfl fun k _ => ?_
  rw [PowerSeries.coeff_rescale,PowerSeries.coeff_exp]
  simp [div_eq_mul_inv]

/-- All linear constraints on actual endpoint coefficients hold on every
order of the same lifted Fourier solution. -/
theorem constrained (hg : L.realizes g) (h7 : 7 ∣ m)
    (B : Matrix I (Deck m) ℂ) (hb : D.restricts L B) :
    ∃ S : Submodule ℂ (Profile m), 4 * groups m ≤ finrank ℂ S ∧ ∀ f ∈ S,
      ∃ v r, D.Strand (fun j => pick j f) (fun j => pick j v) (fun j => pick j r) ∧
        B *ᵥ f = 0 ∧ B *ᵥ v = 0 ∧ B *ᵥ r = 0 := by
  obtain ⟨S,hs,h⟩ := D.lift_restricted hg h7 B hb both
  refine ⟨S,hs,?_⟩
  intro f hf
  obtain ⟨W,hW,e,he⟩ := h f hf
  let U (k : ℕ) (i : Deck m) := PowerSeries.coeff k (W i)
  have hU : U 0 = f := funext fun i =>
    (PowerSeries.coeff_zero_eq_constantCoeff_apply _).trans (e i)
  rw [← hU]
  have h₀ := D.stable_rows both (show U 0 ∈ D.stable both from
    ⟨W,hW,fun i => (PowerSeries.coeff_zero_eq_constantCoeff_apply _).symm⟩)
  let v := U 1
  let r := U 2
  have h₁ : D.angular ℂ *ᵥ v + D.derivative both (U 0) = 0 := by
    funext i
    rw [Pi.add_apply,angular_apply]
    simpa [sum_range_succ,derivative,sum_add_distrib,v,U] using D.fixed_recurrence both W hW i 1
  have h₂ : D.angular ℂ *ᵥ r + D.derivative both v + D.quad both (U 0) = 0 := by
    funext i
    rw [Pi.add_apply,Pi.add_apply,angular_apply]
    simpa [sum_range_succ,derivative,quad,sum_add_distrib,Nat.factorial,r,v,U]
      using D.fixed_recurrence both W hW i 2
  refine ⟨v,r,⟨pick_period _,pick_period _,pick_period _,?_,?_,?_⟩,he 0,he 1,he 2⟩
  · intro j
    rw [← pick_angular,h₀,map_zero]
  · intro j
    have e := congrArg (pick (j+1)) h₁
    rw [map_add,pick_angular,pick_derivative,map_zero] at e
    exact e
  · intro j
    have e := congrArg (pick (j+2)) h₂
    rw [map_add,map_add,pick_angular,pick_derivative (j:=j+1),pick_quad,map_zero] at e
    exact e

end Hepta.Diagram

