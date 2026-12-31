module

public import Poly.HexPlaneParallelModel
public import Poly.HexPlanePairLayout

@[expose] public section

/-! The denominator of the common width is a multiple of the prime
number of pieces. Floor differences count a family of parallel slices. -/

noncomputable section
namespace Poly.HexParallel
open HexStrip HexArrows HexPair

variable {p r m q : ℕ}

namespace Model
variable (M : Model p r m)

def number (i : Axis) : ℕ := count (fun a => M.sweep a = i)

theorem number_lt (i : Axis) : M.number i < p := by
  obtain ⟨a,ha⟩ := M.other i
  classical
  rw [number,count_as_sum,← Finset.card_filter]
  have h := Finset.card_filter_le Finset.univ (fun a => M.sweep a = i)
  have h' := lt_of_le_of_ne h (fun e => ha (Finset.card_filter_eq_iff.mp e a (Finset.mem_univ _)))
  simpa using h'

theorem number_sum : ∑ i, M.number i = p := by
  classical
  simp only [number,count_as_sum]
  rw [Finset.sum_comm]
  simp

private theorem stair_error (hq : (q:ℝ)*M.w = 1) (i : Axis) (t : Faces p m) :
    OnGrid q (M.A.slice le_rfl i (stair q) t -
      (if M.sweep t.1 = i then M.mass t.2 else 0)) := by
  rw [Paving.Axes.slice,stair_inc (show (q:ℝ)*|M.A.a t| = 1 by rw [M.ha,hq]),
    M.hu,M.ha,M.hb,one_mul]
  rw [show (if i = M.sweep t.1 then M.mass t.2 else 0) =
      (if M.sweep t.1 = i then M.mass t.2 else 0) by simp only [eq_comm],
    add_sub_cancel_left]
  split
  · obtain ⟨z,hz⟩ := stair_inc_int q ((M.T.coord le_rfl i).F (M.T.p t)) (M.A.b t)
    exact ⟨z,by rw [hz,mul_left_comm,hq,mul_one]⟩
  · exact .zero _

theorem stair_grid (hq : (q:ℝ)*M.w = 1) (i : Axis) :
    OnGrid q (M.number i * M.total) := by
  have h := onGrid_sum (M.stair_error hq i)
  have he : (∑ t : Faces p m, if M.sweep t.1 = i then M.mass t.2 else 0) =
      M.number i * M.total := by
    rw [Fintype.sum_prod_type,number,count_cast,Finset.sum_mul]
    simp only [Finset.sum_ite_irrel,Finset.sum_const_zero,ite_mul,one_mul,zero_mul,total]
  rw [Finset.sum_sub_distrib,M.A.sum_slice,he,stair_zero,stair_one,sub_zero] at h
  have hi' : OnGrid q ((((3:ℕ):ℝ) - 1 : ℝ)*q) := ⟨q*2*q,by push_cast;ring⟩
  simpa only [sub_sub_cancel] using hi'.sub h

theorem denominator (hp : p.Prime) (h : 3 < p) (hq : (q:ℝ)*M.w = 1) : p ∣ q := by
  let a : Fin p := ⟨0,hp.pos⟩
  let i := M.sweep a
  have hn : 0 < M.number i := count_pos.mpr ⟨a,rfl⟩
  have hs : (p:ℝ)*M.total = 3*q := by
    linear_combination (q:ℝ)*M.area - ((p:ℝ)*M.total)*hq
  obtain ⟨z,hz⟩ := M.stair_grid hq i
  have hd : p ∣ M.number i * 3 * q * q := by
    rw [← Int.natCast_dvd_natCast]
    refine ⟨z,Int.cast_injective (α := ℝ) ?_⟩
    push_cast
    linear_combination (p:ℝ)*hz - ((M.number i:ℝ)*q)*hs
  have n₁ : ¬p ∣ M.number i := fun e => (M.number_lt i).not_ge (Nat.le_of_dvd hn e)
  have n₂ : ¬p ∣ 3 := fun e => h.not_ge (Nat.le_of_dvd (by decide) e)
  by_contra hq'
  simp only [hp.dvd_mul,n₁,n₂,hq',or_self] at hd

theorem ratios (hp : p.Prime) (h : 3 < p) :
    ∃ k : ℕ, 0 < k ∧ (p*k:ℝ)*M.w = 1 ∧ M.total = 3*k := by
  obtain ⟨q,hq,e⟩ := M.A.integral le_rfl M.hw M.ha
  obtain ⟨k,hk⟩ := M.denominator hp h e.symm
  subst q
  rw [Nat.cast_mul] at e
  refine ⟨k,Nat.pos_of_mul_pos_left hq,e.symm,?_⟩
  linear_combination (k:ℝ)*M.area + M.total*e

end Model
end Poly.HexParallel
