module

public import Existence.Nine.DescentRoute

/-! Descent words from odd8/nine24/descent.txt. Move the three sectors of
the zero layer back to the same fundamental triangle, by the inverses of
1, UJ, U respectively. The second operation interchanges corners 1 and 2.
Each triple lists two labels and a witness for the inner half-plane. -/

@[expose] public section
namespace Existence.Nine.Descent

set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

variable (hP : ∀ y : ℂ, y ∈ P ↔ ∀ k : ℕ, k < 9 → -cr ≤ (U^k * y).re)
include hP

theorem layer0 : ∀ x, InTri 0 (pt (aX 8)) (pt (aY 8)) x → OnCell 0 x := by
  refine combine (j := 4) ?_ ?_ ?_ ?_
  · refine combine (j := 2) ?_ ?_ ?_ ?_
    · refine combine (j := 1) ?_ ?_ ?_ ?_
      · exact fun x hx _ hr => False.elim (hr.not_ge (core x hx))
      · exact cell hP [(6,11,1),(2,16,4)] (by decide +kernel) (by decide)
      · exact cell hP [(12,7,8),(16,2,5)] (by decide +kernel) (by decide)
      · exact cell hP [(12,7,8),(16,2,5)] (by decide +kernel) (by decide)
    · exact cell hP [(9,5,2)] (by decide +kernel) (by decide)
    · exact cell hP [(9,5,2)] (by decide +kernel) (by decide)
    · exact cell hP [(9,5,2)] (by decide +kernel) (by decide)
  · exact cell hP [(0,13,8)] (by decide +kernel) (by decide)
  · exact cell hP [(9,5,2)] (by decide +kernel) (by decide)
  · exact cell hP [(9,5,2)] (by decide +kernel) (by decide)

theorem layer1 : ∀ x, InTri 0 (pt (aX 8)) (pt (aY 8)) x → OnCell 1 x := by
  refine combine (j := 4) ?_ ?_ ?_ ?_
  · refine combine (j := 2) ?_ ?_ ?_ ?_
    · refine combine (j := 1) ?_ ?_ ?_ ?_
      · exact fun x hx _ hr => False.elim (hr.not_ge (core x hx))
      · exact cell hP [(7,11,8),(2,15,6)] (by decide +kernel) (by decide)
      · exact cell hP [(7,12,8),(3,17,3)] (by decide +kernel) (by decide)
      · exact cell hP [(7,12,8),(3,17,3)] (by decide +kernel) (by decide)
    · exact cell hP [(4,9,2)] (by decide +kernel) (by decide)
    · exact cell hP [(1,14,6)] (by decide +kernel) (by decide)
    · exact cell hP [(1,14,6)] (by decide +kernel) (by decide)
  · exact cell hP [(4,9,2)] (by decide +kernel) (by decide)
  · exact cell hP [(1,14,7)] (by decide +kernel) (by decide)
  · exact cell hP [(4,9,2)] (by decide +kernel) (by decide)

theorem layer2 : ∀ x, InTri 0 (pt (aX 8)) (pt (aY 8)) x → OnCell 2 x := by
  refine combine (j := 4) ?_ ?_ ?_ ?_
  · refine combine (j := 2) ?_ ?_ ?_ ?_
    · refine combine (j := 1) ?_ ?_ ?_ ?_
      · exact fun x hx _ hr => False.elim (hr.not_ge (core x hx))
      · exact cell hP [(11,7,1),(16,3,4)] (by decide +kernel) (by decide)
      · exact cell hP [(8,12,8),(3,16,4)] (by decide +kernel) (by decide)
      · exact cell hP [(11,7,1),(16,3,4)] (by decide +kernel) (by decide)
    · exact cell hP [(14,0,7)] (by decide +kernel) (by decide)
    · exact cell hP [(14,0,7)] (by decide +kernel) (by decide)
    · exact cell hP [(14,0,7)] (by decide +kernel) (by decide)
  · exact cell hP [(14,0,7)] (by decide +kernel) (by decide)
  · exact cell hP [(5,10,2)] (by decide +kernel) (by decide)
  · exact cell hP [(14,0,7)] (by decide +kernel) (by decide)

theorem fundamental (s : ZMod 3) {x : ℂ} (hx : x ∈ Wt)
    (hp : x ∈ P) (hr : 3/20 < ‖x‖) : Lowers s x := by
  have ha : pt (aX 8) = 1 := by norm_num [xpoint]
  have hb : pt (aY 8) = mid := by
    rw [ypoint,mid]
    push_cast
    ring
  have ht : InTri 0 (pt (aX 8)) (pt (aY 8)) x := by
    rw [ha,hb]; exact of_tri hx
  have hv := s.val_lt
  rw [← ZMod.natCast_zmod_val s]
  rcases show s.val = 0 ∨ s.val = 1 ∨ s.val = 2 by omega with h|h|h
  · rw [h]; exact layer0 hP x ht hp hr
  · rw [h]; exact layer1 hP x ht hp hr
  · rw [h]; exact layer2 hP x ht hp hr

end Existence.Nine.Descent
