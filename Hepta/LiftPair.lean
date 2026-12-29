module
public import Hepta.ShortSums

@[expose] public section
noncomputable section
namespace Hepta.Gr

def N (x : R) := x * dagger x
variable {x y z u v : R} {a b c d e : ℚ}

theorem Pulse.N_eq (h : Pulse x) : N x = 1 := h

theorem At.norm (h : At x a) : At (N x) 0 := by
  simpa [N] using h.mul h.dag

theorem N_add (x y : R) : N (x+y) = N x + N y + x*dagger y + y*dagger x := by
  simp only [N,map_add]
  ring

theorem cross_zero (ha : At x a) (hb : At y b) (hne : a ≠ b) :
    takeAt 0 (x * dagger y) = 0 :=
  (ha.mul hb.dag).skip (fun he => hne (by linarith))

theorem take_pair (ha : At x a) (hb : At y b) (hne : a ≠ b) :
    takeAt 0 (N (x+y)) = N x + N y := by
  rw [N_add,map_add,map_add,map_add,ha.norm.get,hb.norm.get,cross_zero ha hb hne,
    cross_zero hb ha hne.symm,add_zero,add_zero]

theorem take_three (ha : At x a) (hb : At y b) (hc : At z c)
    (h₁ : a ≠ b) (h₂ : a ≠ c) (h₃ : b ≠ c) :
    takeAt 0 (N (x+y+z)) = N x + N y + N z := by
  rw [N_add,map_add,map_add,map_add,take_pair ha hb h₁,hc.norm.get,
    add_mul,map_add,cross_zero ha hc h₂,cross_zero hb hc h₃,map_add,mul_add,
    map_add (takeAt 0),cross_zero hc ha h₂.symm,cross_zero hc hb h₃.symm]
  simp

theorem one_grade {t : ℚ} (h : At (N x) 0) (he : takeAt t x ≠ 0) : At x t := by
  have hx : x ≠ 0 := fun e => he (by rw [e,map_zero])
  have hn : N x ≠ 0 := mul_ne_zero hx (fun e => hx (by rw [← dagger_dagger x,e,map_zero]))
  obtain ⟨s,hs⟩ := at_of_unit (isUnit_of_mul_isUnit_left (h.unit hn))
  have ht : t = s := by_contra (fun ne => he (hs.skip ne))
  rwa [ht]

theorem pair_not_flat (hx : Pulse x) (hy : Pulse y) (ha : At x a) (hb : At y b)
    (hne : a ≠ b) : ¬ At (N (x+y)) 0 := by
  intro h
  have he : At (x+y) a := one_grade h (by rw [map_add,ha.get,hb.skip hne,add_zero]; exact hx.ne)
  have hz := he.skip hne.symm
  rw [map_add,ha.skip hne.symm,hb.get,zero_add] at hz
  exact hy.ne hz

theorem pair_seven (hx : Pulse x) (hy : Pulse y) (h : Pulse (x+y)) :
    x^7 + y^7 = (x+y)^7 := by
  have e := triangle_seven hx hy h.neg (add_neg_cancel _)
  rw [Odd.neg_pow (by decide : Odd 7),← sub_eq_add_neg,sub_eq_zero] at e
  exact e

theorem same_cross (hx : Pulse x) (hy : Pulse y) (h : x + dagger x = y + dagger y) :
    x = y ∨ x = dagger y := by
  have e : (x-y) * (x-dagger y) = 0 := by
    unfold Pulse at hx hy
    linear_combination x*h - hx + hy
  exact (mul_eq_zero.mp e).imp sub_eq_zero.mp sub_eq_zero.mp

theorem N_pair_pow (hx : Pulse x) (hy : Pulse y) (hu : Pulse u) (hv : Pulse v)
    (h : N (x+y) = N (u+v)) (k : ℕ) : N (x^k+y^k) = N (u^k+v^k) := by
  have he : x * dagger y + dagger (x * dagger y) = u * dagger v + dagger (u * dagger v) := by
    rw [N_add,N_add,hx.N_eq,hy.N_eq,hu.N_eq,hv.N_eq] at h
    rw [map_mul,map_mul,dagger_dagger,dagger_dagger]
    linear_combination h
  have hc := same_cross (hx.mul hy.dag) (hu.mul hv.dag) he
  have hc' : (x*dagger y)^k + dagger (x*dagger y)^k =
      (u*dagger v)^k + dagger (u*dagger v)^k := by
    rcases hc with e|e
    · rw [e]
    · rw [e,dagger_dagger,add_comm]
  simp only [map_mul,dagger_dagger,mul_pow] at hc'
  rw [N_add,N_add,(hx.pow k).N_eq,(hy.pow k).N_eq,(hu.pow k).N_eq,(hv.pow k).N_eq]
  simp only [map_pow]
  linear_combination hc'

end Hepta.Gr
