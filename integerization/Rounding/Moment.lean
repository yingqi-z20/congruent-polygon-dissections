module

public import Rounding.MomentBand

@[expose] public section

/-! Sum the absolute coordinate displacements over any finite set of
box centres. Each reference edge is charged only for the centres in
its boundary band, including when different boxes overlap. -/

noncomputable section
namespace Rounding.Graph
open scoped Classical

variable {V E : Type} {G : Graph V E} {d B r R : ℕ} {M : ℝ}
    {s : Finset E} {π : V → Grid d} {z : E → ℝ}

private theorem sum_band_mul (X : Finset (Grid d)) (u : Grid d)
    (r R B : ℕ) (hM : 0 ≤ M) :
    (∑ x ∈ X, if x ∈ box u (r+R) \ box u (r-R) then M * B else 0) * r ≤
      M * B * (d * (4*R) * (2*R+1)^d : ℝ) * (vol d r : ℝ) := by
  let D := box u (r+R) \ box u (r-R)
  have h : ((X ∩ D).card : ℝ) * r ≤ (d * (4*R) * (2*R+1)^d : ℝ) * (vol d r : ℝ) := by
    have hn : (X ∩ D).card * r ≤ D.card * r :=
      Nat.mul_le_mul_right _ (Finset.card_le_card Finset.inter_subset_right)
    unfold vol
    exact_mod_cast hn.trans (box_band_card u r R)
  rw [Finset.sum_ite_mem,Finset.sum_const,nsmul_eq_mul]
  calc
    _ = M * B * (((X ∩ D).card : ℝ) * r) := by unfold D; ring
    _ ≤ _ := by
      rw [mul_assoc (M * B)]
      exact mul_le_mul_of_nonneg_left h (by positivity)

theorem Packed.moment_bound_mul (h : G.Packed s π R M z)
    (hB : ∀ e ∈ s, π (G.dst e) ∈ box (π (G.src e)) B)
    (hM : 0 ≤ M) (hR : R ≤ r) (X : Finset (Grid d)) :
    (∑ x ∈ X, ∑ j : Fin d, |G.moment s π r z x j|) * r ≤
      (s.card : ℝ) * B * d * M * (d * (4*R) * (2*R+1)^d : ℝ) * (vol d r : ℝ) := by
  have hcol (j : Fin d) (_ : j ∈ Finset.univ) :
      (∑ x ∈ X, |G.moment s π r z x j|) * r ≤
        (s.card : ℝ) * (M * B * (d * (4*R) * (2*R+1)^d : ℝ) * (vol d r : ℝ)) := by
    apply (mul_le_mul_of_nonneg_right
      (Finset.sum_le_sum (fun x (_ : x ∈ X) => h.moment_local hB hR x j))
      (Nat.cast_nonneg r)).trans
    rw [Finset.sum_comm,Finset.sum_mul]
    simpa only [nsmul_eq_mul] using Finset.sum_le_card_nsmul s _ _
      (fun e _ => sum_band_mul X (π (G.src e)) r R B hM)
  rw [Finset.sum_comm,Finset.sum_mul]
  apply (Finset.sum_le_card_nsmul _ _ _ hcol).trans
  rw [Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  exact le_of_eq (by ring)

theorem Packed.moment_bound (h : G.Packed s π R M z)
    (hB : ∀ e ∈ s, π (G.dst e) ∈ box (π (G.src e)) B)
    (hM : 0 ≤ M) (hR : R ≤ r) (hr : 0 < r) (X : Finset (Grid d)) :
    (∑ x ∈ X, ∑ j : Fin d, |G.moment s π r z x j|) ≤
      (s.card : ℝ) * B * d * M * (d * (4*R) * (2*R+1)^d : ℝ) * (vol d r : ℝ) / r := by
  rw [le_div_iff₀ (Nat.cast_pos.mpr hr : 0 < (r:ℝ))]
  exact h.moment_bound_mul hB hM hR X

end Rounding.Graph
