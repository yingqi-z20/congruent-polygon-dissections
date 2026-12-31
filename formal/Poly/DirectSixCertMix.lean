module

public import Poly.DirectSixTest

@[expose] public section

/-! The eight vanishing modes after the last two coordinates have
been set to zero are bilinear forms on two quadruples. -/
namespace Poly.DirectSix.Series.Certificate
open Finset

abbrev K := ZMod 181
abbrev Vec := Fin 4 → K
abbrev Mask := Fin 32

def idx (i : Fin 4) : Fin 6 := i.castSucc.castSucc
def restrict (x : Fin 6 → K) : Vec := fun i => x (idx i)

def osc (a : Mask) (s : ℕ) (i : Fin 4) : K := ((6 : K)^s)^pattern a (idx i)

def coeff (a : Mask) (j : Fin 8) (i l : Fin 4) : K :=
  let s := (tone j).val
  let p := osc a s
  (if i = l then p i else 0) -
    p i / phase 6 (pattern a) (s+1) * osc a (s+1) l -
    p l / phase 6 (pattern a) (s-1) * osc a (s-1) i

def pair (a : Mask) (x y : Vec) (j : Fin 8) : K :=
  ∑ i, ∑ l, coeff a j i l * (x i * y l)

private theorem amp4 (a : Mask) {x : Fin 6 → K} (hx : x 4 = 0) (hx' : x 5 = 0) (s : ℕ) :
    amp 6 (pattern a) x s = ∑ i, osc a s i * restrict x i := by
  rw [amp,Fin.sum_univ_castSucc,Fin.sum_univ_castSucc,
    show x (Fin.last 5) = 0 from hx',show x (Fin.last 4).castSucc = 0 from hx,
    mul_zero,mul_zero,add_zero,add_zero]
  rfl

private theorem separate (p q r x y : Vec) (A B : K) :
    (∑ i, p i * (x i*y i)) - (∑ i, p i*x i)/A * (∑ l, q l*y l) -
      (∑ l, p l*y l)/B * (∑ i, r i*x i) =
      ∑ i, ∑ l, ((if i = l then p i else 0) - p i/A*q l - p l/B*r i)*(x i*y l) := by
  simp only [sub_mul,Finset.sum_sub_distrib]
  congr 1
  · congr 1
    · apply sum_congr rfl
      intro i _
      simp [ite_mul]
    · rw [Finset.sum_div,Finset.sum_mul_sum]
      apply sum_congr rfl
      intro i _
      apply sum_congr rfl
      intro l _
      ring
  · rw [Finset.sum_div,Finset.sum_mul_sum,Finset.sum_comm]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro l _
    ring

theorem mix_pair (a : Mask) {x y : Fin 6 → K} (hx : x 4 = 0) (hx' : x 5 = 0)
    (hy : y 4 = 0) (hy' : y 5 = 0) (j : Fin 8) :
    mix 6 (pattern a) x y (tone j) = pair a (restrict x) (restrict y) j := by
  simp only [mix,amp4 a hx hx',amp4 a hy hy',
    amp4 a (x := fun i => x i*y i) (by simp [hx]) (by simp [hx'])]
  exact separate (osc a (tone j)) (osc a ((tone j).val+1)) (osc a ((tone j).val-1))
    (restrict x) (restrict y) _ _

theorem lift_zero {x : Fin 6 → K} (hx : x 4 = 0) (hx' : x 5 = 0)
    (hz : ∀ i, restrict x i = 0) (i : Fin 6) : x i = 0 := by
  fin_cases i
  · exact hz 0
  · exact hz 1
  · exact hz 2
  · exact hz 3
  · exact hx
  · exact hx'

end Poly.DirectSix.Series.Certificate
