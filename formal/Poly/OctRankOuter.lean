module

public import Poly.OctRankSwap

@[expose] public section

/-! The two paths around the outer octagon give distinct values of
the dual form. Each side of length 2 modulo 4 contributes a quadratic
term, and terms on just one letter cancel between the two orders. -/

namespace Poly.HexStrip.Rows.Oct

def side (N : ℕ) (i : Dir) : P := List.replicate N (i,false)

private theorem act_two (i : Dir) (h : W → F) :
    act powers (side 2 i) h = h [] + h [i,i] := by
  change act powers [(i,false),(i,false)] h = _
  simp only [act,powers,Bool.false_eq_true,↓reduceIte,List.map_cons,List.map_nil,
    List.sum_cons,List.sum_nil,add_zero,List.cons_append,List.nil_append]
  rw [add_assoc,← add_assoc (h [i]),CharTwo.add_self_eq_zero,zero_add]

private theorem act_four (i : Dir) (h : W → F) :
    act powers (side 4 i) h = h [] + h [i,i,i,i] := by
  rw [show side 4 i = side 2 i ++ side 2 i from rfl,act_append,act_two,act_two,act_two]
  simp only [List.cons_append,List.nil_append]
  rw [add_assoc,← add_assoc (h [i,i]),CharTwo.add_self_eq_zero,zero_add]

private theorem expand_side (n : ℕ) (i : Dir) (h : W → F) (hh : Bound 5 h) :
    act powers (side (2+4*n) i) h = h [] + h [i,i] + (n:F)*h [i,i,i,i] := by
  induction n generalizing h with
  | zero => simp [act_two]
  | succ n ih =>
    have e : side (2 + 4*(n+1)) i = side 4 i ++ side (2+4*n) i := by
      rw [show 2 + 4*(n+1) = 4 + (2+4*n) by omega,side,List.replicate_add]
      rfl
    rw [e,act_append,act_four]
    simp only [List.nil_append,List.cons_append]
    rw [ih h hh,ih _ (by intro x hx; apply hh; simp; omega)]
    rw [hh [i,i,i,i,i,i] (by simp),hh [i,i,i,i,i,i,i,i] (by simp)]
    push_cast
    ring

private def paired : List W :=
  [[0,0,1,1],[0,0,2,2],[0,0,3,3],[1,1,2,2],[1,1,3,3],[2,2,3,3],
   [1,1,0,0],[2,2,0,0],[3,3,0,0],[2,2,1,1],[3,3,1,1],[3,3,2,2]]

private theorem dual_pairs (a b : Bool) (θ : ℕ → F) (hθ : θ 0 = 1) :
    (paired.map (testForm a b θ)).sum = 1 := by
  have e : xorMap paired (dual a b) = 1 := by
    cases a <;> cases b <;> decide +kernel
  exact (ev_xorMap θ paired (dual a b)).symm.trans (by rw [e,ev_one,hθ])

private theorem quad_sum (n : ℕ) (i j k l : Dir) (h : W → F) (hh : Bound 5 h) :
    let N := 2+4*n
    act powers (side N i ++ side N j ++ side N k ++ side N l) h =
      h [] + h [i,i] + h [j,j] + h [k,k] + h [l,l] +
      (n:F) * (h [i,i,i,i] + h [j,j,j,j] + h [k,k,k,k] + h [l,l,l,l]) +
      (h [i,i,j,j] + h [i,i,k,k] + h [i,i,l,l] + h [j,j,k,k] + h [j,j,l,l] + h [k,k,l,l]) := by
  let A (p : P) (u : W) := act powers p (fun v => h (u ++ v))
  have step (p : P) (z : Dir) (u : W) :
      A (side (2+4*n) z ++ p) u =
        A p u + A p (u++[z,z]) + (n:F)*A p (u++[z,z,z,z]) := by
    unfold A
    rw [act_append,expand_side n z]
    · simp only [List.nil_append,List.append_assoc]
    · intro x hx
      apply act_zero
      intro v
      apply hh
      simp only [List.length_append]
      omega
  have done (u : W) : A [] u = h u := by simp [A,act]
  have vanish (a b c d e f : Dir) (u : W) : h (a::b::c::d::e::f::u) = 0 := by
    apply hh; simp
  dsimp only
  rw [List.append_assoc,List.append_assoc,← List.append_nil (side (2+4*n) l)]
  change A _ [] = _
  simp only [step,done,List.nil_append,List.cons_append,vanish,mul_zero,add_zero]
  ring

theorem outer_ne (a b : Bool) (θ : ℕ → F) (hθ : θ 0 = 1) (N : ℕ) (hN : N%4 = 2) :
    act powers (side N 0 ++ side N 1 ++ side N 2 ++ side N 3) (testForm a b θ) ≠
    act powers (side N 3 ++ side N 2 ++ side N 1 ++ side N 0) (testForm a b θ) := by
  let h := testForm a b θ
  have hn : N = 2 + 4*(N/4) := by omega
  apply sub_ne_zero.mp
  rw [hn,quad_sum _ _ _ _ _ h (testForm_bound a b θ),quad_sum _ _ _ _ _ h (testForm_bound a b θ)]
  have he := dual_pairs a b θ hθ
  change (paired.map h).sum = 1 at he
  simp only [paired,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] at he
  have aux {x y u v : F} (e : x = y) (f : u+v = 1) : x+u-(y+v) ≠ 0 := by
    rw [e,add_sub_add_left_eq_sub,CharTwo.sub_eq_add,f]
    exact one_ne_zero
  apply aux
  · ring
  · refine Eq.trans ?_ he
    abel

end Poly.HexStrip.Rows.Oct
