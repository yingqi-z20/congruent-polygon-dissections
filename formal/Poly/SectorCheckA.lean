module

public import Poly.SectorCheckUniform
public import Poly.SectorWindow

@[expose] public section

/-! The eight admissible lists of area lines for which a rising edge
remains after trimming. The largest two tests are partitioned to keep
memory bounded during kernel reduction. -/
namespace Poly.Lift.Restrict.Check

def liveForms := (forms .A).filter fun L => !(rises (edges .A L)).isEmpty

private def a : List Counts := [(3,2),(2,3),(4,1),(5,0),(1,4),(0,5)]
private def b : List Counts := [(3,2),(5,1),(7,0),(1,3)]
private def c : List Counts := [(3,2),(6,0),(0,4)]
private def d : List Counts := [(2,3),(4,2),(6,1),(8,0),(0,4)]
private def e : List Counts := [(4,2),(7,1),(1,3)]
private def f : List Counts := [(4,2),(7,0),(1,4)]
private def g : List Counts := [(2,3),(6,0)]
private def h : List Counts := [(6,0),(1,4)]

set_option maxRecDepth 50000 in
private theorem live_eq : liveForms = [a,b,c,d,e,f,g,h] := by decide +kernel

private def E := edges .A a
private def T := inspect E

private theorem a0 : ((rises E).take 16).all T = true := by decide +kernel
private theorem a1 : (((rises E).drop 16).take 16).all T = true := by decide +kernel
private theorem a2 : (((rises E).drop 32).take 16).all T = true := by decide +kernel
private theorem a3 : ((rises E).drop 48).all T = true := by decide +kernel

private theorem checked_a : verifies a = true := by
  change (rises E).all T = true
  refine block 16 a0 (block 16 a1 ?_)
  rw [List.drop_drop]
  refine block 16 a2 ?_
  rw [List.drop_drop]
  exact a3

private def F := edges .A d
private def U := inspect F

private theorem d0 : ((rises F).take 10).all U = true := by decide +kernel
private theorem d1 : (((rises F).drop 10).take 10).all U = true := by decide +kernel
private theorem d2 : ((rises F).drop 20).all U = true := by decide +kernel

private theorem checked_d : verifies d = true := by
  change (rises F).all U = true
  refine block 10 d0 (block 10 d1 ?_)
  rw [List.drop_drop]
  exact d2

private theorem checked_b : verifies b = true := by decide +kernel
private theorem checked_c : verifies c = true := by decide +kernel
private theorem checked_e : verifies e = true := by decide +kernel
private theorem checked_f : verifies f = true := by decide +kernel
private theorem checked_g : verifies g = true := by decide +kernel
private theorem checked_h : verifies h = true := by decide +kernel

theorem verified (L : List Counts) (hL : L ∈ liveForms) : verifies L = true := by
  have hh : liveForms.all verifies = true := by
    rw [live_eq]
    simp only [List.all_cons,List.all_nil,checked_a,checked_b,checked_c,checked_d,
      checked_e,checked_f,checked_g,checked_h,Bool.true_and]
  exact List.all_eq_true.mp hh L hL

end Poly.Lift.Restrict.Check
