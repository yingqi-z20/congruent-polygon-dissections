module
public import Hepta.HexPair

@[expose] public section
noncomputable section
namespace Hepta.Mirror.Hex
open Complex Jet
open scoped ComplexConjugate

open Gr Finset
variable (M : Hex) {j k : ℕ}


def d := ((M.r:ℂ)-conj (M.r:ℂ))*(M.A-M.B)/3

theorem dn (ne : M.A ≠ M.B) : M.d ≠ 0 :=
  div_ne_zero (mul_ne_zero M.dif (sub_ne_zero.mpr ne)) (by norm_num)

theorem dc (ne : M.A ≠ M.B) : M.C-M.d ≠ 0 := by
  intro he
  have hh := congrArg conj he
  have hd : conj M.d= -M.d := by
    have hc : conj (3:ℂ) = 3 := by simpa using conj_ofReal 3
    simp [d,M.realA,M.realB,hc]
    ring
  rw [map_sub,M.realC,hd,map_zero] at hh
  exact M.dn ne (by linear_combination (hh-he)/2)

theorem q_half (ne : M.A≠M.B) : M.A*(M.r:ℂ)+M.B*conj (M.r:ℂ)=(M.C+3*M.d)/2 := by
  rw [d,← (M.force ne).1]
  linear_combination (M.A+M.B)*M.rs/2

theorem p_half (ne : M.A≠M.B) : M.A*conj (M.r:ℂ)+M.B*M.r=(M.C-3*M.d)/2 := by
  rw [d,← (M.force ne).1]
  linear_combination (M.A+M.B)*M.rs/2

theorem q_square (ne : M.A≠M.B) :
    M.A^2*(M.r:ℂ)+M.B^2*conj (M.r:ℂ)-M.C^2= -3/4*(M.C-M.d)^2 := by
  rw [d,← (M.force ne).1,M.rs']
  linear_combination ((M.A-M.B)^2/3)*(Q42.sixth M.prim)

theorem p_square (ne : M.A≠M.B) :
    M.A^2*conj (M.r:ℂ)+M.B^2*M.r-M.C^2= -3/4*(M.C+M.d)^2 := by
  rw [d,← (M.force ne).1,M.rs']
  linear_combination ((M.A-M.B)^2/3)*(Q42.sixth M.prim)

theorem diffEq (ne : M.A≠M.B) (j p q) (v : Duo) :
    gap (M.D.term j p q v) =
      (M.trace (p+q) j-M.C^(p+q))*v false-(M.trace' (p+q) j-M.C^(p+q))*v true := by
  rw [gap,M.row,M.row',ite_eq_left (M.mixed ne),ite_eq_left (M.mixed ne),M.realC,pow_add]
  ring

theorem mid (ne : M.A≠M.B) (hj : j%6=0) (p q : ℕ) (he : p+q=1) (w : Duo) :
    gap (M.D.term j p q w)=0 := by
  have hh : (M.r:ℂ)^j=1 := by rw [← pow_mod_eq M.prim.pow_eq_one j,hj,pow_zero]
  rw [M.diffEq ne,he]
  simp [trace,trace',← map_pow,hh,(M.force ne).1]

def low (z : ℂ) := (M.C+M.d)^2+(M.C-M.d)^2*z
def high (z : ℂ) := (M.C-M.d)^2+(M.C+M.d)^2*z

theorem bottom (ne : M.A≠M.B) (hj : j%6=5) (p q : ℕ) (he : p+q=2) {v : Duo}
    (hv : M.D.term j 0 0 v=0) :
    gap (M.D.term j p q v) = -3/4*M.low ((M.u:ℂ)^j)*v false := by
  rw [M.diffEq ne,he,M.aligned (M.mixed ne) hv,trace,trace',← map_pow,M.turn_five hj,conj_conj,
    M.p_square ne,M.q_square ne,low]
  ring

theorem top (ne : M.A≠M.B) (hj : j%6=1) (p q : ℕ) (he : p+q=2) {v : Duo}
    (hv : M.D.term j 0 0 v=0) :
    gap (M.D.term j p q v) = -3/4*M.high ((M.u:ℂ)^j)*v false := by
  rw [M.diffEq ne,he,M.aligned (M.mixed ne) hv,trace,trace',← map_pow,M.turn_one hj,
    M.q_square ne,M.p_square ne,high]
  ring

end Hepta.Mirror.Hex

