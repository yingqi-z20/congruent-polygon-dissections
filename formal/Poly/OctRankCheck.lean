module

public import Poly.OctRankData

@[expose] public section

/-! The certificate checks for the 16 possible images of the path.
All cubic and quartic changes of profile are included symbolically. -/

namespace Poly.HexStrip.Rows.Oct

set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

private def check (a b : Bool) (i : Dir) : Bool :=
  [false,true].all fun f => [false,true].all fun r =>
    [0,1,2,3].all fun t => test a b i f r t

private theorem checked (a b : Bool) (i : Dir) : check a b i = true := by
  cases a <;> cases b <;> fin_cases i <;> decide +kernel


private theorem all_words (u : W) : u ∈ words u.length := by
  induction u with
  | nil => simp [words]
  | cons d u ih =>
    rw [List.length_cons, words]
    exact List.mem_flatMap.mpr ⟨d, by fin_cases d <;> decide,
      List.mem_map.mpr ⟨u, ih, rfl⟩⟩

theorem checked_column (a b : Bool) (i : Dir) (f r : Bool) (u v : W)
    (h : u.length + v.length ≤ 3) :
    column a b (4 - (u.length + v.length)) i f r u v =
      if u = [] ∧ v = [] then column a b 4 i false false [] [] else 0 := by
  have ht : u.length + v.length ∈ [0,1,2,3] := by
    simp only [List.mem_cons, List.not_mem_nil]
    omega
  have hf : f ∈ [false,true] := by cases f <;> decide
  have hr : r ∈ [false,true] := by cases r <;> decide
  have z := List.all_eq_true.mp (List.all_eq_true.mp
    (List.all_eq_true.mp (checked a b i) f hf) r hr) _ ht
  have hu : u.length ∈ List.range (u.length + v.length + 1) := List.mem_range.mpr (by omega)
  have z' := List.all_eq_true.mp (List.all_eq_true.mp z u.length hu) u (all_words u)
  rw [Nat.add_sub_cancel_left] at z'
  simpa using (beq_iff_eq.mp (List.all_eq_true.mp z' v (all_words v)))

end Poly.HexStrip.Rows.Oct
