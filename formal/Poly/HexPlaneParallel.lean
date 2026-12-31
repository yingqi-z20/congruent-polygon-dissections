module

public import Poly.HexPlaneParallelBasic

@[expose] public section

/-! All hypotheses of the strip model follow from the dissection. In
particular, no common interval of projected coordinates is assumed. -/

noncomputable section
namespace Poly
open Set HexStrip HexArrows
open Hepta hiding hit

variable {p r : ℕ}

private theorem next_hit {m : ℕ} {T : Paving (2*3) (Faces p m)} (A : T.Axes)
    {t s : Faces p m} (h : T.u s = T.u t) (e : T.p s = T.p t + T.v t) (x : ℝ) :
    hit A (A.U t) x s ↔ hit A (A.U t) x t := by
  obtain ⟨hu,ha⟩ := A.equal_u le_rfl h
  simp only [hit,Paving.Axes.lo,Paving.Axes.hi,Paving.Axes.amount,e,hu,ha,↓reduceIte,
    Paving.Coord.snd,A.delta_v le_rfl,A.distinct t,add_zero]

namespace ParallelStrips
variable (D : Dissection 6 p) (H : ParallelStrips D.P r)

def sweep (A : (H.paving D).Axes) (a : Fin p) :=
  A.U (a,⟨0,(positive (H.paving D)).2⟩)

theorem sweep_eq (A : (H.paving D).Axes) (t : Faces p H.size) :
    A.U t = H.sweep D A t.1 := by
  unfold sweep
  exact (A.equal_u le_rfl (t := t) (t' := (t.1,⟨0,(positive (H.paving D)).2⟩)) rfl).1

private theorem linked (a : Fin p) (j : Fin r) (l : ℕ) (hl : l+1 < (H.S j).m) :
    (H.paving D).p (a,H.order.symm ⟨j,⟨l+1,hl⟩⟩) =
      (H.paving D).p (a,H.order.symm ⟨j,⟨l,by omega⟩⟩) +
      (H.paving D).v (a,H.order.symm ⟨j,⟨l,by omega⟩⟩) := by
  dsimp only [paving]
  rw [H.order.apply_symm_apply,H.order.apply_symm_apply]
  simp only [v,c,iso_sub]
  abel

private theorem row_hit (A : (H.paving D).Axes) (a : Fin p) (j : Fin r)
    (l : Fin (H.S j).m) (x : ℝ) :
    hit A (H.sweep D A a) x (a,H.order.symm ⟨j,l⟩) ↔
    hit A (H.sweep D A a) x (a,H.order.symm ⟨j,⟨0,(H.S j).pos⟩⟩) := by
  obtain ⟨l,hl⟩ := l
  induction l with
  | zero => rfl
  | succ l ih =>
    refine Iff.trans ?_ (ih (by omega))
    have h := next_hit A (by rfl) (H.linked D a j l hl) x
    rw [H.sweep_eq] at h
    exact h

def model (A : (H.paving D).Axes) : HexParallel.Model p r H.size where
  T := H.paving D
  A := A
  C := H.copies D
  w := ‖H.w‖ / sideLength 3
  hw := div_pos (norm_pos_iff.mpr H.wn) (sideLength_pos le_rfl)
  mass l := ‖H.v (H.order l)‖ / sideLength 3
  lane l := (H.order l).1
  first j := H.order.symm ⟨j,⟨0,(H.S j).pos⟩⟩
  sweep := H.sweep D A
  ha t := by
    rw [A.abs_a le_rfl]
    exact congrArg (· / sideLength 3) ((D.f t.1).toRealLinearIsometryEquiv.norm_map _)
  hb t := by
    rw [A.abs_b le_rfl]
    exact congrArg (· / sideLength 3) ((D.f t.1).toRealLinearIsometryEquiv.norm_map _)
  hu := H.sweep_eq D A
  uniform a l x := by
    have h := H.row_hit D A a (H.order l).1 (H.order l).2 x
    rw [Sigma.eta,Equiv.symm_apply_apply] at h
    exact h

theorem total (A : (H.paving D).Axes) :
    (H.model D A).total = (∑ j, (H.S j).totalLength) / sideLength 3 := by
  change ∑ l, ‖H.v (H.order l)‖ / sideLength 3 = _
  rw [← Finset.sum_div,H.order.sum_comp (fun l => ‖H.v l‖),Fintype.sum_sigma]
  rfl

/-- With circumradius one and side length B, the common sweep is
B/(p*k), and the total length of the independent paths is 3*k*B. -/
theorem lengths (hp : p.Prime) (h : 3 < p) :
    ∃ k : ℕ, 0 < k ∧ 3*k < 2*r ∧ sideLength 3 = p*k*‖H.w‖ ∧
      ∑ j, (H.S j).totalLength = 3*k*sideLength 3 := by
  let A := (H.paving D).axes (n := 3) le_rfl
  obtain ⟨k,hk,hb,hw,ht⟩ := (H.model D A).bound hp h
  rw [H.total] at ht
  have hs := (sideLength_pos le_rfl).ne'
  change (p:ℝ)*k*(‖H.w‖ / sideLength 3) = 1 at hw
  rw [← mul_div_assoc,div_eq_iff hs,one_mul] at hw
  exact ⟨k,hk,hb,hw.symm,(div_eq_iff hs).mp ht⟩

end ParallelStrips

/-- Two parallel equal-width strips, even if disconnected, cannot
produce a prime number of copies greater than three. -/
theorem hexagon_parallel_two_impossible (hp : p.Prime) (h : 3 < p) :
    ¬ ParallelDissection 6 p 2 := by
  rintro ⟨D,⟨H⟩⟩
  exact (H.model D ((H.paving D).axes (n := 3) le_rfl)).impossible hp h

end Poly
