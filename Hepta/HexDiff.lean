module
public import Hepta.HexRows

@[expose] public section
noncomputable section
namespace Hepta.Mirror.Hex
open Complex Jet
open scoped ComplexConjugate

open Gr Finset
variable (M : Hex) {j k : ℕ}


def gap (v : Duo) := v false-v true
def waveSum (j : ℕ) := (M.r:ℂ)^j+(conj (M.r:ℂ))^j
def sign : ℂ := if M.rev then -1 else 1

@[simp] theorem gap_zero : gap 0=0 := by simp [gap]
theorem gap_add (v w : Duo) : gap (v+w) = gap v + gap w := by
  simp [gap];ring
theorem gap_scale (t : ℂ) (v : Duo) : gap (t • v) = t*gap v := by simp [gap,mul_sub]

theorem base_gap (j v) : gap (M.D.term j 0 0 v) = (M.waveSum j + M.sign)*gap v := by
  rw [gap,M.row,M.row']
  cases h : M.rev <;> simp [trace,trace',waveSum,sign,h,gap] <;> ring

theorem dir_gap (hr : M.rev=false) (j n) (v : Duo) :
    gap (M.D.term j n 0 v) =
    (M.trace n j+M.C^n)*v false-(M.trace' n j+conj M.C^n)*v true := by
  rw [gap,M.row,M.row'];simp [hr];ring

theorem mix_gap (hr : M.rev=true) (j n) (v : Duo) :
    gap (M.D.term j n 0 v) =
    (M.trace n j-M.C^n)*v false-(M.trace' n j-conj M.C^n)*v true := by
  rw [gap,M.row,M.row'];simp [hr];ring

theorem turn_neg (hj : j%6=3) : (M.r:ℂ)^j= -1 := by
  rw [← pow_mod_eq M.prim.pow_eq_one j,hj]
  linear_combination ((M.r:ℂ)+1)*(Q42.sixth M.prim)

theorem turn_one (hj : j%6=1) : (M.r:ℂ)^j=M.r := by
  rw [← pow_mod_eq M.prim.pow_eq_one j,hj,pow_one]

theorem turn_two (hj : j%6=2) : (M.r:ℂ)^j= -conj (M.r:ℂ) := by
  rw [← pow_mod_eq M.prim.pow_eq_one j,hj,M.rs']
  linear_combination (Q42.sixth M.prim)

theorem turn_four (hj : j%6=4) : (M.r:ℂ)^j= -(M.r:ℂ) := by
  rw [← pow_mod_eq M.prim.pow_eq_one j,hj,show 4=3+1 from rfl,pow_succ,M.turn_neg (by decide),neg_one_mul]

theorem turn_five (hj : j%6=5) : (M.r:ℂ)^j= conj (M.r:ℂ) := by
  rw [← pow_mod_eq M.prim.pow_eq_one j,hj,show 5=4+1 from rfl,pow_succ,
    M.turn_four (by decide),neg_mul,← sq,M.turn_two (by decide),neg_neg]

theorem s_neg_two (hj : j%6=3) : M.waveSum j= -2 := by
  rw [waveSum,← map_pow,M.turn_neg hj,map_neg,map_one];ring

theorem s_one (hj : j%6=1 ∨ j%6=5) : M.waveSum j=1 := by
  rw [waveSum,← map_pow]
  rcases hj with h|h
  · rw [M.turn_one h,M.rs]
  rw [M.turn_five h,conj_conj,add_comm,M.rs]

theorem s_neg_one (hj : j%6=2 ∨ j%6=4) : M.waveSum j= -1 := by
  rw [waveSum,← map_pow]
  rcases hj with h|h
  · rw [M.turn_two h,map_neg,conj_conj];linear_combination -M.rs
  rw [M.turn_four h,map_neg];linear_combination -M.rs

namespace Start
variable {M} {v w y : Duo} (h : M.Start j v w y)
include h

theorem zeroes : (M.waveSum j+M.sign)*gap v=0 := by
  rw [← M.base_gap,h.zero];simp [gap]

theorem first : (M.waveSum (j+1)+M.sign)*gap w + gap (M.D.term j 1 0 v)=0 := by
  rw [← M.base_gap,← gap_add,h.one,gap_zero]

theorem second : (M.waveSum (j+2)+M.sign)*gap y + gap (M.D.term (j+1) 1 0 w) +
    (2:ℂ)⁻¹ * gap (M.D.term j 2 0 v)=0 := by
  rw [← M.base_gap,← gap_add,← gap_scale,← gap_add,h.two,gap_zero]

theorem nonzero (he : gap v=0) : v false ≠ 0 := by
  intro hh
  have hv : v true=0 := (sub_eq_zero.mp he).symm.trans hh
  have hi := congrFun h.zero false
  rw [M.row] at hi
  simp [shared,hh,hv,duo] at hi

end Start
end Hepta.Mirror.Hex

