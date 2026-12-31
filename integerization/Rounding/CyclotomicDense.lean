module

public import Rounding.OrbitCyclotomic

@[expose] public section

/-! Density of the additive step group used in the exact balancing
criterion and lemma D. A discrete subgroup of the plane has rank at
most two. Rotate a small nonzero step to obtain a second direction and
round the coefficients in this basis. -/

noncomputable section
namespace Rounding
variable {n : ℕ} {s ζ : ℂ}

/-- Any subgroup of the plane of rank greater than two has arbitrarily
short nonzero elements. -/
theorem small_step (Γ : AddSubgroup ℂ) (hr : 2 < Module.finrank ℤ Γ)
    {ε : ℝ} (he : 0 < ε) : ∃ v ∈ Γ, v ≠ 0 ∧ ‖v‖ < ε := by
  by_contra! h
  let L := Γ.toIntSubmodule
  have hd : DiscreteTopology L := by
    apply discreteTopology_of_isOpen_singleton_zero
    rw [Metric.isOpen_iff]
    rintro _ rfl
    refine ⟨ε,he,?_⟩
    intro v hv
    rw [Metric.mem_ball,dist_zero_right] at hv
    apply Set.mem_singleton_iff.mpr
    apply Subtype.ext
    by_contra hv₀
    exact (h v.val v.property hv₀).not_gt hv
  have hd' : DiscreteTopology (Submodule.span ℤ (L : Set ℂ)) := by
    rwa [Submodule.span_eq]
  have hle := (Submodule.span ℝ (L : Set ℂ)).finrank_le
  rw [Complex.finrank_real_complex] at hle
  have heq := Real.finrank_eq_int_finrank_of_discrete hd'
  rw [Set.finrank,Set.finrank,Submodule.span_eq] at heq
  exact hr.not_ge (heq.symm.trans_le hle)

private theorem scalar_parts (hi : ζ.im ≠ 0) (z : ℂ) :
    ∃ a b : ℝ, z = (a : ℂ) + (b : ℂ) * ζ := by
  let b := z.im / ζ.im
  refine ⟨z.re - b * ζ.re,b,?_⟩
  apply Complex.ext
  · simp
  · simp [b,div_mul_cancel₀ _ hi]

private theorem round_error (a : ℝ) (u : ℂ) :
    ‖(a : ℂ) * u - (⌊a⌋ : ℤ) • u‖ ≤ ‖u‖ := by
  rw [zsmul_eq_mul,← sub_mul,← Complex.ofReal_intCast,← Complex.ofReal_sub,norm_mul,
    Complex.norm_real,Real.norm_eq_abs]
  change |Int.fract a| * ‖u‖ ≤ ‖u‖
  rw [abs_of_nonneg (Int.fract_nonneg a)]
  exact mul_le_of_le_one_left (norm_nonneg _) (Int.fract_lt_one a).le

theorem dense_rotated (Γ : AddSubgroup ℂ) (hr : 2 < Module.finrank ℤ Γ)
    (hζ : ‖ζ‖ = 1) (hi : ζ.im ≠ 0) (hrot : ∀ v ∈ Γ, ζ * v ∈ Γ) :
    Dense (Γ : Set ℂ) := by
  rw [Metric.dense_iff]
  intro z ε he
  obtain ⟨v,hv,hv₀,hδ⟩ := small_step Γ hr (half_pos he)
  obtain ⟨a,b,h⟩ := scalar_parts hi (z / v)
  rw [div_eq_iff hv₀,add_mul,mul_assoc] at h
  refine ⟨⌊a⌋ • v + ⌊b⌋ • (ζ*v),?_,Γ.add_mem (Γ.zsmul_mem hv _) (Γ.zsmul_mem (hrot v hv) _)⟩
  rw [Metric.mem_ball,dist_comm,dist_eq_norm_sub,h,add_sub_add_comm]
  apply (norm_add_le _ _).trans_lt
  apply (add_le_add (round_error a v) (round_error b (ζ*v))).trans_lt
  rw [norm_mul,hζ,one_mul]
  exact (add_lt_add hδ hδ).trans_eq (add_halves ε)

theorem cyclotomic_dense (hn : 0 < n) (hζ : IsPrimitiveRoot ζ n) (hs : s ≠ 0)
    (hr : 4 ≤ n.totient) : Dense (cyclotomicGroup s ζ : Set ℂ) := by
  have hu := hζ.norm'_eq_one hn.ne'
  apply dense_rotated _ _ hu
  · intro hi
    have ht := Nat.totient_le n
    apply hζ.pow_ne_one_of_pos_of_lt (l := 2) (by decide) (by omega)
    calc
      ζ^2 = ζ * (starRingEnd ℂ) ζ := by rw [Complex.conj_eq_iff_im.mpr hi,sq]
      _ = 1 := by rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,hu,one_pow,Complex.ofReal_one]
  · intro v hv
    have h := Orbit.cyclotomic_rotate hn hζ s 1
    rw [pow_one] at h
    rw [← h]
    exact AddSubgroup.mem_map.mpr ⟨v,hv,rfl⟩
  · rw [cyclotomic_rank hn hζ hs]
    omega

end Rounding
