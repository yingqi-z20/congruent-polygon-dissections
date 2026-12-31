module

public import Poly.SignedFlowMeasure

@[expose] public section

/-! The direction-by-direction normalization used with the torus
lemma. The sum over source layers fixes the total mass, and cyclic
symmetry forces all n directional integrals to be equal. -/

noncomputable section
namespace Poly.Signed.Flow
open Set Hepta Complex MeasureTheory
open scoped Classical

variable {n p q B : ℕ} {G : Graph n p q} {f : Current n}

private def rotation (i : Fin n) : ℂ ≃ₗᵢ[ℝ] ℂ where
  toLinearEquiv := LinearEquiv.ofBijective (LinearMap.mulLeft ℝ (rot i))
    (Equiv.mulLeft₀ (rot i) (rot_ne i)).bijective
  norm_map' z := by
    change ‖rot i*z‖ = _
    rw [norm_mul,rot_norm,one_mul]

theorem direction_total [NeZero n] (g : Fin n → ℂ → ℝ)
    (h : ∀ r i z, g (r+i) (rot r*z) = g i z) (i : Fin n) :
    (∑ j, ∫ z, g j z) = (n:ℝ) * ∫ z, g i z := by
  have ht (j : Fin n) : (∫ z, g j z) = ∫ z, g i z := by
    let r := j-i
    have h' (z : ℂ) : g j (rotation r z) = g i z := by
      change g j (rot r*z) = _
      simpa only [r,sub_add_cancel] using h r i z
    rw [← (rotation r).measurePreserving.integral_comp
      (rotation r).toHomeomorph.measurableEmbedding (g j)]
    simp only [h']
  rw [Finset.sum_congr rfl (fun j _ => ht j)]
  simp

variable [NeZero p] [NeZero q]

theorem Solution.source_sum (h : Solution G B f) :
    Off (fun z => (∑ i, f i z) = (p:ℤ)*chi (frame n 1) z) := by
  apply h.balance.mono
  intro z hz
  have he := Finset.sum_congr (s₁ := Finset.univ) rfl (fun c _ => hz (.inl c))
  simp only [Graph.div_apply,Graph.src,Graph.dst,Graph.demand,Graph.area,Graph.sign] at he
  rw [Finset.sum_comm] at he
  simpa using he

theorem Solution.total_mass (h : Solution G B f) :
    (∑ i, ∫ z, (f i z : ℝ)) = (p:ℝ)*volume.real (frame n 1) := by
  rw [← integral_finsetSum _ (fun i _ => h.patches.integrable i)]
  have hP := Tests.measurable (cost_frame G.hn one_ne_zero)
  rw [← integral_indicator_one hP,← integral_const_mul]
  apply integral_congr_ae
  apply h.source_sum.ae.mono
  intro z hz
  have he := congrArg (fun x : ℤ => (x:ℝ)) hz
  simpa [chi,Set.indicator] using he

theorem Solution.direction_mass [NeZero n] (h : Solution G B f) (i : Fin n) :
    (n:ℝ)*(∫ z, (f i z : ℝ)) = (p:ℝ)*volume.real (frame n 1) := by
  rw [← direction_total (fun i z => (f i z : ℝ)) (fun r i z => by rw [h.invariant]) i]
  exact h.total_mass

theorem Solution.zero_mean [NeZero n] (h : Solution G B f) (w : Fin n → ℂ → ℝ)
    (hi : ∀ i, Integrable (w i) volume)
    (hr : ∀ r i z, w (r+i) (rot r*z) = w i z)
    (hm : (∑ i, ∫ z, w i z) = (p:ℝ)*volume.real (frame n 1)) (i : Fin n) :
    (∫ z, (f i z : ℝ) - w i z) = 0 := by
  rw [integral_sub (h.patches.integrable i) (hi i),sub_eq_zero]
  apply mul_left_cancel₀ (by exact_mod_cast NeZero.ne n : (n:ℝ) ≠ 0)
  rw [h.direction_mass,← direction_total w hr i,hm]

end Poly.Signed.Flow
