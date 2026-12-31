module

public import Poly.DirectSixCertMix

@[expose] public section

/-! All degree-three and degree-four monomials in lexicographic
order. The lookup table for multiplication by one variable is
verified as an identity for arbitrary values of the variables. -/
namespace Poly.DirectSix.Series.Certificate
open Finset

def cubic (x : Vec) : Fin 20 → K :=
  ![x 0*x 0*x 0,
    x 0*x 0*x 1,
    x 0*x 0*x 2,
    x 0*x 0*x 3,
    x 0*x 1*x 1,
    x 0*x 1*x 2,
    x 0*x 1*x 3,
    x 0*x 2*x 2,
    x 0*x 2*x 3,
    x 0*x 3*x 3,
    x 1*x 1*x 1,
    x 1*x 1*x 2,
    x 1*x 1*x 3,
    x 1*x 2*x 2,
    x 1*x 2*x 3,
    x 1*x 3*x 3,
    x 2*x 2*x 2,
    x 2*x 2*x 3,
    x 2*x 3*x 3,
    x 3*x 3*x 3]

def quartic (x : Vec) : Fin 35 → K :=
  ![x 0*x 0*x 0*x 0,
    x 0*x 0*x 0*x 1,
    x 0*x 0*x 0*x 2,
    x 0*x 0*x 0*x 3,
    x 0*x 0*x 1*x 1,
    x 0*x 0*x 1*x 2,
    x 0*x 0*x 1*x 3,
    x 0*x 0*x 2*x 2,
    x 0*x 0*x 2*x 3,
    x 0*x 0*x 3*x 3,
    x 0*x 1*x 1*x 1,
    x 0*x 1*x 1*x 2,
    x 0*x 1*x 1*x 3,
    x 0*x 1*x 2*x 2,
    x 0*x 1*x 2*x 3,
    x 0*x 1*x 3*x 3,
    x 0*x 2*x 2*x 2,
    x 0*x 2*x 2*x 3,
    x 0*x 2*x 3*x 3,
    x 0*x 3*x 3*x 3,
    x 1*x 1*x 1*x 1,
    x 1*x 1*x 1*x 2,
    x 1*x 1*x 1*x 3,
    x 1*x 1*x 2*x 2,
    x 1*x 1*x 2*x 3,
    x 1*x 1*x 3*x 3,
    x 1*x 2*x 2*x 2,
    x 1*x 2*x 2*x 3,
    x 1*x 2*x 3*x 3,
    x 1*x 3*x 3*x 3,
    x 2*x 2*x 2*x 2,
    x 2*x 2*x 2*x 3,
    x 2*x 2*x 3*x 3,
    x 2*x 3*x 3*x 3,
    x 3*x 3*x 3*x 3]

def advance : Fin 20 → Fin 4 → Fin 35 :=
  ![![0,1,2,3],
    ![1,4,5,6],
    ![2,5,7,8],
    ![3,6,8,9],
    ![4,10,11,12],
    ![5,11,13,14],
    ![6,12,14,15],
    ![7,13,16,17],
    ![8,14,17,18],
    ![9,15,18,19],
    ![10,20,21,22],
    ![11,21,23,24],
    ![12,22,24,25],
    ![13,23,26,27],
    ![14,24,27,28],
    ![15,25,28,29],
    ![16,26,30,31],
    ![17,27,31,32],
    ![18,28,32,33],
    ![19,29,33,34]]

def pureFourth : Fin 4 → Fin 35 := ![0,20,30,34]

set_option maxHeartbeats 2000000 in
theorem advance_eval (x : Vec) (r : Fin 20) (i : Fin 4) :
    quartic x (advance r i) = cubic x r * x i := by
  fin_cases r <;> fin_cases i <;> simp [quartic,advance,cubic] <;> ring

theorem pure_eval (x : Vec) (i : Fin 4) : quartic x (pureFourth i) = x i ^ 4 := by
  fin_cases i <;> simp [quartic,pureFourth] <;> ring

end Poly.DirectSix.Series.Certificate
