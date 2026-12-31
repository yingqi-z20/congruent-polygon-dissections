module

public import TrianglePieces.Balance

@[expose] public section

/-! The reference signal of a regular polygon, computed by summing over its
n radial sectors. The only nonzero classes occur at the original vertices. -/
noncomputable section
namespace Poly.Pieces
open Set Complex Hepta TriGrid
open scoped Real Classical
variable {n : ℕ} {z : ℂ}

def v (i : Fin n) := root n ^ i.val
def verts (n : ℕ) : Finset ℂ := Finset.univ.image (@v n)

theorem v_inj (hn : 0 < n) : Function.Injective (@v n) := by
  let _ : NeZero n := ⟨hn.ne'⟩
  exact fun i j h => Fin.ext ((root_primitive hn).pow_inj i.isLt j.isLt h)

theorem v_next (hn : 3 ≤ n) [NeZero n] (i : Fin n) : v (i+1) = v i * root n := by
  rw [v,v,Fin.val_add,Fin.val_one',Nat.mod_eq_of_lt (show 1 < n by omega),← pow_succ]
  simpa only [← (root_primitive (show 0 < n by omega)).eq_orderOf] using
    pow_mod_orderOf (root n) (i.val+1)

theorem mem_verts (hn : 0 < n) : z ∈ verts n ↔ z ∈ crown n 1 := by
  let _ : NeZero n := ⟨hn.ne'⟩
  simp only [verts,Finset.mem_image,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨i,rfl⟩
    exact sec_vertex hn _
  intro hz
  obtain ⟨j,hj,h⟩ := (root_primitive hn).eq_pow_of_pow_eq_one
    (show z^n = 1 from Eq.trans hz (one_pow _))
  exact ⟨⟨j,hj⟩,h⟩

theorem verts_card (hn : 0 < n) : (verts n).card = n := by
  rw [verts,Finset.card_image_of_injective _ (v_inj hn),Finset.card_univ,Fintype.card_fin]

theorem norm_v (hn : 0 < n) (i : Fin n) : ‖v i‖ = 1 :=
  crown_unit hn norm_one (sec_vertex hn i.val)

theorem v_ne (i : Fin n) : v i ≠ 0 := pow_ne_zero _ (sec_root_ne n)

def demand (n : ℕ) (z : ℂ) := if z ∈ verts n then π-step n else 0

theorem demand_nn (hn : 3 ≤ n) (z : ℂ) : 0 ≤ demand n z := by
  unfold demand
  split <;> linarith [(sec_step_bounds hn).2]

theorem demand_lt (hn : 3 ≤ n) (z : ℂ) : demand n z < π := by
  unfold demand
  split <;> linarith [Real.pi_pos,(sec_step_bounds hn).1]

theorem n_step (hn : 0 < n) : (n:ℝ)*step n = 2*π :=
  mul_div_cancel₀ _ (by exact_mod_cast hn.ne')

theorem demand_sum (hn : 3 ≤ n) {s : Finset ℂ} (hs : verts n ⊆ s) :
    ∑ z ∈ s, demand n z = ((n:ℝ)-2)*π := by
  unfold demand
  rw [Finset.sum_ite_mem,Finset.inter_eq_right.mpr hs,Finset.sum_const,
    verts_card (by omega),nsmul_eq_mul,mul_sub,n_step (by omega)]
  ring

private def fan (hn : 3 ≤ n) (i : Fin n) : Tri :=
  ⟨0,v i,v i * root n,by rw [v,← pow_succ]; exact (sector_cell hn i).thick⟩

private theorem fan_values (hn : 3 ≤ n) (i : Fin n) (z : ℂ) :
    (fan hn i).mass z = (if z = 0 then step n else 0) +
      (if z = v i then ang 1 (root n) 0 else 0) +
      (if z = v i * root n then ang (root n) 0 1 else 0) := by
  have h := v_ne i
  have harg : arg (root n) = step n := by
    rw [root,cis,arg_exp_mul_I,← Real.Angle.toReal_coe]
    exact Real.Angle.toReal_coe_eq_self_iff.mpr
      ⟨by linarith [(sec_step_bounds hn).1,Real.pi_pos],(sec_step_bounds hn).2.le⟩
  have scale (a b c : ℂ) : ang (v i*a) (v i*b) (v i*c) = ang a b c := by
    rw [ang,← mul_sub,← mul_sub,mul_div_mul_left _ _ h]; rfl
  have h₁ := scale 1 (root n) 0
  have h₂ := scale (root n) 0 1
  simp only [mul_zero,mul_one] at h₁ h₂
  have h₀ : ang 0 (v i) (v i*root n) = step n := by
    rw [ang,sub_zero,sub_zero,mul_div_cancel_left₀ _ h,harg,abs_of_pos (sec_step_bounds hn).1]
  simp only [fan,Tri.mass,h₁,h₂,h₀]

private theorem fan_base_angles (hn : 3 ≤ n) :
    ang 1 (root n) 0 + ang (root n) 0 1 = π - step n := by
  let i : Fin n := ⟨0,by omega⟩
  have h : (interior (tri 0 1 (root n))).Nonempty := by
    simpa [sec,i,tri] using (sector_cell hn i).thick
  have harg : arg (root n) = step n := by
    rw [root,cis,arg_exp_mul_I,← Real.Angle.toReal_coe]
    exact Real.Angle.toReal_coe_eq_self_iff.mpr
      ⟨by linarith [(sec_step_bounds hn).1,Real.pi_pos],(sec_step_bounds hn).2.le⟩
  have hsum := angle_sum h
  rw [ang,sub_zero,sub_zero,div_one,harg,abs_of_pos (sec_step_bounds hn).1] at hsum
  linarith

theorem signal_frame (hn : 3 ≤ n) (z : ℂ) : signal (frame n 1) z = twice (demand n z) := by
  have hp : 0 < n := by omega
  let _ : NeZero n := ⟨hp.ne'⟩
  have ht : Tiling (frame n 1) (fun i => (fan hn i).body) := by
    simp only [fan,Tri.body,v,← pow_succ]
    exact sector_tiling hn
  have hs (b : ℝ) : (∑ i : Fin n, if z = v i then b else 0) =
      if z ∈ verts n then b else 0 := by
    have he := Finset.sum_image (f := fun w => if z = w then b else 0)
      (s := Finset.univ) (v_inj hp).injOn
    rw [← he,Finset.sum_ite_eq]; rfl
  have he := Equiv.sum_comp (Equiv.addRight (1 : Fin n))
    (fun i => if z = v i then ang (root n) 0 1 else 0)
  change (∑ i : Fin n, if z = v (i+1) then ang (root n) 0 1 else 0) = _ at he
  simp_rw [v_next hn] at he
  rw [signal_triangles ht]
  simp_rw [fan_values hn]
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,he,hs,hs,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,add_assoc,map_add]
  have h₀ : twice ((n:ℝ)*(if z = 0 then step n else 0)) = 0 := by
    split
    · rw [n_step hp,two_mul,map_add,twice_pi,zero_add]
    · rw [mul_zero,map_zero]
  rw [h₀,zero_add,demand]
  split <;> simp only [fan_base_angles hn,add_zero]

end Poly.Pieces
