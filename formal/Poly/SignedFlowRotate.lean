module

public import Poly.SignedFlowAnchor

@[expose] public section

/-! Whole-route rotation, with the same cyclic action on currents and
their divergences. All these equalities include boundary points. -/

noncomputable section
namespace Poly.Signed.Flow
open Set Hepta Complex
open scoped Classical

variable {n p q A B : ℕ} [NeZero n] {G : Graph n p q} {f : Current n}

def spin (r : Fin n) : Current n →+ Current n where
  toFun f i z := f ((Equiv.addLeft r).symm i) ((rot r)⁻¹*z)
  map_zero' := rfl
  map_add' _ _ := rfl

theorem spin_apply (r i : Fin n) (f : Current n) (z : ℂ) :
    spin r f (r+i) (rot r*z) = f i z := by
  change f ((Equiv.addLeft r).symm (Equiv.addLeft r i)) ((rot r)⁻¹*(rot r*z)) = _
  rw [inv_mul_cancel_left₀ (rot_ne _),Equiv.symm_apply_apply]

def sweep (f : Current n) : Current n := ∑ r : Fin n, spin r f

theorem sweep_invariant (f : Current n) (r i : Fin n) (z : ℂ) :
    sweep f (r+i) (rot r*z) = sweep f i z := by
  simp only [sweep,Finset.sum_apply]
  symm
  apply Fintype.sum_equiv (Equiv.addLeft r)
  intro j
  obtain ⟨l,rfl⟩ := (Equiv.addLeft j).surjective i
  obtain ⟨x,rfl⟩ := (Equiv.mulLeft₀ (rot j) (rot_ne j)).surjective z
  change spin j f (j+l) (rot j*x) = spin (r+j) f (r+(j+l)) (rot r*(rot j*x))
  rw [spin_apply,← add_assoc,← mul_assoc,← rot_add,spin_apply]

theorem Single.spin (r : Fin n) (h : Single G A f) : Single G A (spin r f) := by
  obtain ⟨i,c,K,hc,hk,hl,rfl⟩ := h
  refine ⟨r+i,c,{z | (rot r)⁻¹*z ∈ K},hc,?_,?_,?_⟩
  · simpa only [add_zero] using hk.pre (rot r)⁻¹ 0
  · intro z hz
    simpa only [mul_inv_cancel_left₀ (rot_ne r)] using (G.legal_rotate r i _).mpr (hl _ hz)
  · funext j z
    obtain ⟨l,rfl⟩ := (Equiv.addLeft r).surjective j
    obtain ⟨x,rfl⟩ := (Equiv.mulLeft₀ (rot r) (rot_ne r)).surjective z
    change Flow.spin r _ (r+l) (rot r*x) = channel _ _ _ (r+l) (rot r*x)
    rw [spin_apply]
    simp [channel,chi,inv_mul_cancel_left₀ (rot_ne r)]

theorem Fine.spin (r : Fin n) (h : Fine G A B f) : Fine G A B (spin r f) := by
  obtain ⟨ι,t,a,hn,hs,rfl⟩ := h
  exact ⟨ι,t,fun i => Flow.spin r (a i),hn,fun i => (hs i).spin _,map_sum _ _ _⟩

theorem Fine.sweep (h : Fine G A B f) : Fine G A (n*B) (sweep f) := by
  simpa only [Flow.sweep,Finset.card_univ,Fintype.card_fin] using
    Fine.sum Finset.univ (fun i _ => h.spin i)

namespace Graph

variable [NeZero p] [NeZero q] (G : Graph n p q)

def move (r : Fin n) : Charge p q →+ Charge p q where
  toFun b c z := b ((G.turn r).symm c) ((rot r)⁻¹*z)
  map_zero' := rfl
  map_add' _ _ := rfl

omit [NeZero n] in
theorem move_apply (r : Fin n) (b : Charge p q) (c : Layer p q) (z : ℂ) :
    G.move r b c z = b ((G.turn r).symm c) ((rot r)⁻¹*z) := rfl

theorem move_div (r : Fin n) (f : Current n) :
    G.move r (G.div f) = G.div (spin r f) := by
  funext c z
  obtain ⟨a,rfl⟩ := (G.turn r).surjective c
  obtain ⟨x,rfl⟩ := (Equiv.mulLeft₀ (rot r) (rot_ne r)).surjective z
  change G.move r _ (G.turn r a) (rot r*x) = G.div _ _ (rot r*x)
  rw [move_apply,Equiv.symm_apply_apply,inv_mul_cancel_left₀ (rot_ne r),div_apply,div_apply]
  apply Fintype.sum_equiv (Equiv.addLeft r)
  intro i
  simp only [Equiv.coe_addLeft,step_add,← mul_sub,spin_apply,← turn_src,← turn_dst,
    Equiv.apply_eq_iff_eq]

def total : Charge p q →+ Charge p q where
  toFun b := ∑ r, G.move r b
  map_zero' := by simp
  map_add' _ _ := by simp [Finset.sum_add_distrib]

omit [NeZero n] in
theorem total_apply (b : Charge p q) (c : Layer p q) (z : ℂ) :
    G.total b c z = ∑ r, b ((G.turn r).symm c) ((rot r)⁻¹*z) := by
  change (∑ r, G.move r b) c z = _
  rw [Finset.sum_apply,Finset.sum_apply]
  rfl

theorem sweep_div (f : Current n) : G.div (sweep f) = G.total (G.div f) := by
  simp only [sweep,map_sum,← move_div]
  rfl

end Graph

end Poly.Signed.Flow
