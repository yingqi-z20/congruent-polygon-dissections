module
public import Hepta.LiftKernel

@[expose] public section
noncomputable section
namespace Hepta
open Matrix Module Jet Finset

namespace Jet
variable {I J : Type} [Fintype I] [Fintype J]

theorem least (A : Matrix I J Mass) (φ : Mass →+* Ser) :
    nullity (A.map intoFrac) ≤ finrank ℂ (liftSpace (A.map φ)) := by
  apply le_trans _ (lift_dimension _)
  have h : ((A.map φ).map frac).rank ≤ (A.map intoFrac).rank :=
    Height.specialize_rank A intoFrac intoFrac_inj (frac.comp φ)
  have h₁ := rank_nullity (A.map intoFrac)
  have h₂ := rank_nullity ((A.map φ).map frac)
  omega

end Jet

namespace Diagram
variable {g : Fin 5 → Placement} {m : ℕ} [NeZero m] (D : Diagram g m)
    (a : ℂ →+ ℂ) {L : Layout 7} {u : Deck m → ℂ}

def stable : Submodule ℂ (Deck m → ℂ) := liftSpace (D.matrix.map (Jet.eval a))

theorem stable_bound (hg : L.realizes g) (h₇ : 7 ∣ m) :
    4 * groups m ≤ finrank ℂ (D.stable a) :=
  (D.kernel_bounds.{0} hg h₇).1.trans (Jet.least _ _)

theorem recurrence (h : u ∈ D.stable a) :
    ∃ f : ℕ → Deck m → ℂ, f 0 = u ∧ ∀ v n,
      (∑ i, ∑ k ∈ range (n+1),
        D.valAt a i v ^ k / (Nat.factorial k : ℂ) * f (n-k) (D.perm i v)) = 0 := by
  classical
  obtain ⟨W,hW,e⟩ := h
  refine ⟨fun k i => PowerSeries.coeff k (W i),funext fun i =>
    (PowerSeries.coeff_zero_eq_constantCoeff_apply _).trans (e i),fun v n => ?_⟩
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

theorem stable_rows (h : u ∈ D.stable a) : D.angular ℂ *ᵥ u = 0 := by
  obtain ⟨f,rfl,hf⟩ := D.recurrence a h
  funext v
  rw [angular_apply]
  simpa using hf v 0

theorem two_coeff (h : u ∈ D.stable a) :
    ∃ w y, D.angular ℂ *ᵥ w + D.derivative a u = 0 ∧
      D.angular ℂ *ᵥ y + D.derivative a w + D.quad a u = 0 := by
  obtain ⟨f,rfl,hf⟩ := D.recurrence a h
  refine ⟨f 1,f 2,?_,?_⟩
  · funext v
    rw [Pi.add_apply,angular_apply]
    simpa [sum_range_succ,derivative,sum_add_distrib] using hf v 1
  · funext v
    rw [Pi.add_apply,Pi.add_apply,angular_apply]
    simpa [sum_range_succ,derivative,quad,sum_add_distrib,Nat.factorial] using hf v 2

end Diagram
end Hepta

