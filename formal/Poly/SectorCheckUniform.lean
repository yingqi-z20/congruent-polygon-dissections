module

public import Poly.SectorReverse
public import Poly.SectorUniform

@[expose] public section

/-! For B, C, D, D5 and E a pair of neighboring states of different
lengths already contradicts the corner equations. Each closed boolean
test is reduced by the kernel. -/
namespace Poly.Lift.Restrict.Check

theorem block {α : Type} {P : α → Bool} {l : List α} (n : ℕ)
    (ha : (l.take n).all P = true) (hb : (l.drop n).all P = true) :
    l.all P = true := by
  rw [← List.take_append_drop n l,List.all_append,ha,hb,Bool.true_and]

private theorem typeB : uniform .B = true := by decide +kernel
private theorem typeC : uniform .C = true := by decide +kernel
private theorem typeD : uniform .D = true := by decide +kernel
private theorem typeD5 : uniform .D5 = true := by decide +kernel

private def good (U : State) := (states .E).all fun V =>
  (U.length == V.length) || !(compatible .E U V)

private theorem part0 : ((states .E).take 8).all good = true := by decide +kernel
private theorem part1 : (((states .E).drop 8).take 8).all good = true := by decide +kernel
private theorem part2 : (((states .E).drop 16).take 8).all good = true := by decide +kernel
private theorem part3 : ((states .E).drop 24).all good = true := by decide +kernel

private theorem typeE : uniform .E = true := by
  change (states .E).all good = true
  refine block 8 part0 (block 8 part1 ?_)
  rw [List.drop_drop]
  refine block 8 part2 ?_
  rw [List.drop_drop]
  exact part3

theorem uniform_except {K : Kind} (h : K ≠ .A) : uniform K = true := by
  cases K
  · contradiction
  · exact typeB
  · exact typeC
  · exact typeD
  · exact typeD5
  · exact typeE

theorem must_A {K : Kind} {D : Field} {r α : ℝ}
    (hp : Parameter D r α) (hs : ∀ j, D j ∈ states K) (hf : Fits K D) (hc : Periodic D) :
    K = .A := by
  by_contra hn
  exact uniform_impossible hp hc (uniform_ok (uniform_except hn) hf hs hc)

end Poly.Lift.Restrict.Check
