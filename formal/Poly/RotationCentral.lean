module

public import Poly.RotationSelect

@[expose] public section

/-! Two points on one circle with equal supporting height are either
equal or reflected. Applied at the centre, the two possible offsets
sum to the exterior angle. The selected contacts exclude that pair. -/

noncomputable section
namespace Poly.Rotation
open Set Hepta Complex OrbitGroups
open scoped Real ComplexConjugate Classical

variable {n k : ℕ} {D : Dissection n k} {c a z x y : ℂ} {w θ φ : ℝ}
  {i j : Fin k}

theorem equal_im (hh : x.im = y.im) (hn : ‖x‖ = ‖y‖) :
    x = y ∨ x = -conj y := by
  have he := congrArg (·^2) hn
  rw [Complex.sq_norm,Complex.sq_norm,normSq_apply,normSq_apply,hh,add_left_inj,
    ← sq,← sq,sq_eq_sq_iff_eq_or_eq_neg] at he
  rcases he with h|h
  · exact .inl (Complex.ext h hh)
  exact .inr (Complex.ext (by simp [h]) (by simp [hh]))

theorem angle_pair (hn : 5 ≤ n) (hθ : θ ∈ Ioo (0:ℝ) (step n))
    (hφ : φ ∈ Ioo (0:ℝ) (step n))
    (hh : height (base n) (cis θ) = height (base n) (cis φ)) :
    θ = φ ∨ θ+φ = step n := by
  have hα := (sec_step_bounds (by omega : 3 ≤ n)).2
  have ht : θ ∈ Ico 0 (2*π) := ⟨hθ.1.le,by linarith [hθ.2,Real.pi_pos]⟩
  have hp : φ ∈ Ico 0 (2*π) := ⟨hφ.1.le,by linarith [hφ.2,Real.pi_pos]⟩
  change (cis θ/base n).im = (cis φ/base n).im at hh
  rcases equal_im hh (by simp only [norm_div,cis_norm]) with he|he
  · exact .inl (cis_inj ht hp ((div_left_inj₀ (base_ne hn)).mp he))
  right
  have hr := sec_root_ne n
  have hd := base_ne hn
  have hconj : conj (base n) * root n = -base n := by
    rw [base,dir,one_mul,map_sub,conj_root,map_one,sub_mul,inv_mul_cancel₀ hr,one_mul]
    ring
  have he' : cis θ = cis (step n-φ) := by
    rw [map_div₀,← inv_eq_conj (cis_norm φ)] at he
    rw [cis_sub,← root]
    apply (div_left_inj₀ hd).mp
    rw [he]
    have ht' := cis_ne φ
    have hd' := Common.conj_ne hd
    field_simp
    linear_combination -hconj
  have hθ' := cis_inj ht ⟨by linarith [hφ.2],by linarith [hφ.1,Real.pi_pos]⟩ he'
  linarith

theorem bool_bound {ι : Type*} (J : Finset ι) (f : ι → Bool)
    (hi : ∀ i ∈ J, ∀ j ∈ J, f i = f j → i=j) : J.card ≤ 2 := by
  have h := Finset.card_le_card_of_injOn (s := J) (t := Finset.univ) f
    (fun _ _ => Finset.mem_univ _) (fun i hi' j hj => hi i hi' j hj)
  simpa using h

namespace Views
variable (V : Views D c w)

theorem center_phase (hn : 5 ≤ n) (ha : a ∈ crown n 1) (hi : i ∈ V.touches a)
    (hc : D.f i c = 0) :
    w * height (base n) (cis (V.theta a i)) = height (dir n a) a := by
  have hh := (V.theta_spec hn ha hi).2.level
  rw [hc,zero_add,← real_smul,map_smul,smul_eq_mul] at hh
  have he : height (dir n a) (a*cis (V.theta a i)) = height (base n) (cis (V.theta a i)) := by
    change (a*cis _/dir n a).im = (cis _/base n).im
    rw [dir_mul n a,mul_div_mul_left _ _ (crown_ne ha (by omega) one_ne_zero)]
    rfl
  rwa [he] at hh

theorem shared_vertex (hi : z ∈ crown n (V.angle i)) (hj : z ∈ crown n (V.angle j))
    (hc : D.f i c = D.f j c) (hb : V.rev i = V.rev j) : i = j := by
  obtain ⟨u,hu,he⟩ := V.block_vertex hi
  obtain ⟨v,hv,he'⟩ := V.block_vertex hj
  have huv : u = v := Subtype.ext (hu.trans hv.symm)
  apply part_injective D
  apply view_injective V.pos (D.f i c)
  rw [← block,he,hc,← block,he',huv,hb]

theorem centered_bound (hn : 5 ≤ n) (ha : a ∈ crown n 1) {s : Bool}
    {J : Finset (Fin k)} (hs : J ⊆ V.touches a)
    (ht : ∀ i ∈ J, ∀ j ∈ J, V.offset s a i = V.offset s a j ∨
      step n < V.offset s a i + V.offset s a j) :
    (J.filter (fun i => D.f i c = 0)).card ≤ 2 := by
  apply bool_bound _ V.rev
  intro i hi j hj hb
  obtain ⟨hi,hci⟩ := Finset.mem_filter.mp hi
  obtain ⟨hj,hcj⟩ := Finset.mem_filter.mp hj
  obtain ⟨h₁,h₁'⟩ := V.theta_spec hn ha (hs hi)
  obtain ⟨h₂,h₂'⟩ := V.theta_spec hn ha (hs hj)
  have he := (V.center_phase hn ha (hs hi) hci).trans (V.center_phase hn ha (hs hj) hcj).symm
  have he' := angle_pair hn h₁ h₂ (mul_left_cancel₀ V.pos.ne' he)
  have hθ : V.theta a i = V.theta a j := by
    have hh := ht i hi j hj
    rw [offset,offset,hb] at hh
    split at hh <;> rcases he' with h | h <;> rcases hh with hh | hh <;> linarith
  have hv := h₁'.vertex
  rw [hθ] at hv
  exact V.shared_vertex hv h₂'.vertex (hci.trans hcj.symm) hb

/-- A selection of at least six vertex contacts with at most two at the
outer centre. Other sides may use different selections. -/
theorem central_selection (hn : 5 ≤ n) (hk : 3 ≤ k) (ha : a ∈ crown n 1) :
    ∃ J ⊆ V.touches a, 6 ≤ J.card ∧ (J.filter (fun i => D.f i c = 0)).card ≤ 2 := by
  obtain ⟨_,J,hJ,hc,he⟩ := V.selection hn hk ha
  exact ⟨J,hJ,(V.six hn hk ha).trans hc,V.centered_bound hn ha hJ he⟩

end Views
end Poly.Rotation
