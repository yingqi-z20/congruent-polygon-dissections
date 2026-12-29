module
public import Hepta.HighExtreme

@[expose] public section
noncomputable section
namespace Hepta.Mirror.Hub
open Complex Jet
open scoped ComplexConjugate

open Gr Finset
variable (M : Hub) {j k : ℕ}


open Q42 Set

theorem pair_or {p : ℂ} (hp : p∈crown 7 1) : M.pair p ∨ M.cluster p :=
  or_iff_not_imp_left.mpr (M.packed (subset_convexHull ℝ _ hp))

theorem outside_one (hc : M.c<0) : M.pair 1 := by
  have hp : (1:ℂ)∈crown 7 1 := rfl
  refine (M.pair_or hp).resolve_right (M.extreme hp ?_)
  intro x hx
  rw [distance_side hx hp,one_re]
  exact mul_le_mul_of_nonpos_right (crown_re hx) hc.le

variable {ρ : ℂ} (h : Compass ρ)
include h

theorem outside_three (hc : 0<M.c) : M.pair (ρ^18) := by
  have hp : ρ^18∈crown 7 1 := (h.corner 3).trans (one_pow _).symm
  refine (M.pair_or hp).resolve_right (M.extreme hp ?_)
  intro x hx
  rw [distance_side hx hp]
  obtain ⟨i,hi,rfl⟩ := h.seventh.eq_pow_of_pow_eq_one
    ((show x^7=(1:ℂ)^7 from hx).trans (one_pow _))
  rw [← pow_mul]
  exact mul_le_mul_of_nonneg_right (far_re h hi).1 hc.le

theorem negative (hc : M.c<0) :
    M.pair 1 ∧ ¬M.pair (ρ^18) ∧ M.cluster (ρ^18) := by
  have hp := M.outside_one hc
  have hn := M.away h hp
  exact ⟨hp,hn,M.packed (subset_convexHull ℝ _ ((h.corner 3).trans (one_pow _).symm)) hn⟩

theorem positive (hc : 0<M.c) :
    M.pair (ρ^18) ∧ ¬M.pair 1 ∧ M.cluster 1 := by
  have hp := M.outside_three h hc
  have hn : ¬M.pair 1 := fun he => M.away h he hp
  exact ⟨hp,hn,M.packed (subset_convexHull ℝ _ (show (1:ℂ)^7=(1:ℂ)^7 from rfl)) hn⟩

end Hepta.Mirror.Hub

