module

public import Poly.SignedFlowRotate

@[expose] public section

/-! Endpoint cancellation on the auxiliary plane. Merge is a sum over
the possible displacements. Outside finitely many lines it commutes
with the complete rotation sum. -/

noncomputable section
namespace Poly.Signed.Flow
open Set Hepta Complex
open scoped Classical

variable {n p q k : ℕ} [NeZero n] [NeZero p] [NeZero q]

namespace Graph
variable (G : Graph n p q)

private theorem merge_move (r : Fin n) (f : Fn) (z : ℂ)
    (hz : ∀ d : G.disk k, unique n (z-d.val)) (c : Layer p q) :
    G.move r (G.merge k f) c z = G.merge k (push (rot r) f) c z := by
  rw [move_apply,merge,carry_apply,carry_apply]
  refine Finset.sum_nbij' (rot r*·) (rot (-r)*·) (fun _ h => disk_rot _ h)
    (fun _ h => disk_rot _ h) (by intro d _; rw [rot_neg,inv_mul_cancel_left₀ (rot_ne _)])
    (by intro d _; rw [rot_neg,mul_inv_cancel_left₀ (rot_ne _)]) ?_
  intro d hd
  let y := (rot r)⁻¹*z-d
  have hy : rot r*y = z-rot r*d := by
    rw [show y = _ from rfl,mul_sub,mul_inv_cancel_left₀ (rot_ne _)]
  have hu : unique n y := by
    have h := hz ⟨_,disk_rot r hd⟩
    rw [← hy] at h
    intro i j hi hj
    exact add_left_cancel (h _ _ ((wins_rot r _ _).mpr hi) ((wins_rot r _ _).mpr hj))
  have he : G.anchor k (z-rot r*d) = (rot r*d,c) ↔
      G.anchor k y = (d,(G.turn r).symm c) := by
    rw [← hy,G.anchor_rot k r hu]
    simp only [Prod.ext_iff,mul_right_inj' (rot_ne r),Equiv.eq_symm_apply]
  simp only [he,push,AddMonoidHom.coe_mk,ZeroHom.coe_mk,mul_sub,
    inv_mul_cancel_left₀ (rot_ne r),y]

theorem merge_total (k : ℕ) (f : Fn) :
    Off (fun z => ∀ c, G.total (G.merge k f) c z = G.merge k (orbit n f) c z) := by
  apply (Off.all (fun d : G.disk k => off_shift (off_unique n) d.val)).mono
  intro z hz c
  rw [total_apply,orbit_apply,map_sum,Finset.sum_apply,Finset.sum_apply]
  exact Finset.sum_congr rfl (fun r _ => G.merge_move r f z hz c)

def initial (c : Layer p q) : Set ℂ := G.area c ∩ {z | wins (0:Fin n) z}

def start : Charge p q := ∑ c, G.sign c • place (G.initial c) (0,c)

def input : Fn := ∑ c, G.sign c • chi (G.initial c)

omit [NeZero p] [NeZero q] in
theorem start_value (c : Layer p q) (z : ℂ) :
    G.start c z = if wins (0:Fin n) z then G.demand c z else 0 := by
  simp only [start,Finset.sum_apply,Pi.smul_apply]
  rw [Fintype.sum_eq_single c]
  · simp only [place,initial,demand,chi,mem_inter_iff,mem_ofPred_eq,sub_zero,ite_true,zsmul_eq_mul]
    split_ifs <;> simp_all
  · intro d hd
    simp [place,Ne.symm hd]

theorem sum_start {z : ℂ} (hz : unique n z) (c : Layer p q) : G.total G.start c z = G.demand c z := by
  rw [total_apply,Fintype.sum_eq_single (angle n z)]
  · rw [start_value,wedge_iff,ite_eq_left (wins_angle _)]
    have h := G.demand_rot (angle n z) ((G.turn (angle n z)).symm c) ((rot (angle n z))⁻¹*z)
    rwa [Equiv.apply_symm_apply,mul_inv_cancel_left₀ (rot_ne _),eq_comm] at h
  intro r hr
  rw [start_value,wedge_iff]
  exact ite_eq_right (fun h => hr (hz _ _ h (wins_angle z)))

/-- Summing over layers after rotation permutes the layer labels. -/
theorem sum_input {z : ℂ} (hz : unique n z) : orbit n G.input z = imbalance n p q z := by
  have hh (x : ℂ) : G.input x = ∑ c, G.start c x := by
    simp only [input,Finset.sum_apply,Pi.smul_apply,start_value]
    apply Finset.sum_congr rfl
    intro c _
    simp only [initial,demand,chi,mem_inter_iff,mem_ofPred_eq,zsmul_eq_mul]
    split_ifs <;> simp_all
  have he : orbit n G.input z = ∑ c, G.total G.start c z := by
    simp only [orbit_apply,Finset.sum_apply,total_apply]
    rw [Finset.sum_comm (s := (Finset.univ : Finset (Layer p q)))]
    apply Finset.sum_congr rfl
    intro r _
    change G.input ((rot r)⁻¹*z) = _
    rw [hh]
    exact Fintype.sum_equiv (G.turn r) _ _ (fun c => by rw [Equiv.symm_apply_apply])
  simp only [he,G.sum_start hz,Layer,Fintype.sum_sum_type]
  simp [demand,area,sign,imbalance,sub_eq_add_neg]

/-- The base connectors and the auxiliary jumps have opposite total
charges at every merged auxiliary vertex. -/
theorem balance {f : Fn} (k : ℕ) (hf : Off (fun z => orbit n f z = imbalance n p q z)) :
    Off (fun z => ∀ c, G.total (G.start - G.merge k G.input + G.merge k f) c z = G.demand c z) := by
  have he : Off (fun z => orbit n f z = orbit n G.input z) :=
    (hf.and (off_unique n)).mono fun _ h => h.1.trans (G.sum_input h.2).symm
  have hm := carry_off (G.disk k) (G.anchor k) he
  apply ((off_unique n).and ((G.merge_total k G.input).and ((G.merge_total k f).and hm))).mono
  rintro z ⟨hz,h₁,h₂,h₃⟩ c
  rw [map_add,map_sub,Pi.add_apply,Pi.add_apply,Pi.sub_apply,Pi.sub_apply,
    G.sum_start hz,h₁ c,h₂ c]
  rw [show G.merge k (orbit n f) c z = G.merge k (orbit n G.input) c z from h₃ c,
    sub_add_cancel]

end Graph

end Poly.Signed.Flow
