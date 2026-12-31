module

public import Existence.Nine.Generic
public import Existence.Nine.FanBase
public import Existence.Nine.Data.TabV
public import Existence.Nine.Data.TabW

/-! Recover the individual chamber tests from checked blocks. The last two
entries of the vertex table are comparison polygons, not weighted chambers.
We identify their fan triangles separately, including on their boundaries. -/

@[expose] public section
noncomputable section

namespace Existence.Nine
open Table Data Poly.Winding Finset

/-- The blocks abut and cover precisely the interval from `lo` to `stop`. -/
def blockCover (stop : ℕ) : ℕ → List (ℕ × ℕ) → Bool
  | lo, [] => Nat.beq lo stop
  | lo, (a,m) :: rest => Nat.beq lo a && blockCover stop (a+m) rest

private theorem cell_in_block {bb : ℕ} {v w : ℕ → ℕ} {lo m c : ℕ}
    (h : cellsOK bb v w lo m = true) (hl : lo ≤ c) (hu : c < lo+m) :
    cellOK bb (v c) (w c) = true := by
  induction m with
  | zero => omega
  | succ m ih =>
    rw [cellsOK, Bool.and_eq_true, Nat.add_eq] at h
    rcases lt_or_eq_of_le (show c ≤ lo+m by omega) with hc|hc
    · exact ih h.1 hc
    · rw [hc]
      exact h.2

theorem cell_of_blocks {bb : ℕ} {v w : ℕ → ℕ} {lo stop c : ℕ} {blocks : List (ℕ × ℕ)}
    (cover : blockCover stop lo blocks = true)
    (ok : ∀ b ∈ blocks, cellsOK bb v w b.1 b.2 = true)
    (hl : lo ≤ c) (hu : c < stop) : cellOK bb (v c) (w c) = true := by
  induction blocks generalizing lo with
  | nil =>
    rw [blockCover, Nat.beq_eq] at cover
    omega
  | cons b bs ih =>
    obtain ⟨a,m⟩ := b
    rw [blockCover, Bool.and_eq_true, Nat.beq_eq] at cover
    obtain ⟨rfl,hbs⟩ := cover
    rcases lt_or_ge c (lo+m) with h|h
    · exact cell_in_block (ok (lo,m) (by simp)) hl h
    · exact ih hbs (fun b hb => ok b (List.mem_cons_of_mem _ hb)) h

/-- Translate the recursive sum into an ordinary sum over the table columns. -/
theorem classSum_eq (w : ℕ) (s : ZMod 3) (m : ℕ) :
    classSum w s.val m =
      ∑ l ∈ range m, if (l : ZMod 3) = s then wA w l else 0 := by
  induction m with
  | zero => simp [classSum]
  | succ m ih =>
    rw [classSum, Nat.add_eq, ih, sum_range_succ]
    have e : Nat.mod m 3 = s.val ↔ (m : ZMod 3) = s := by
      rw [← (ZMod.val_injective 3).eq_iff, ZMod.val_natCast]
      rfl
    simp only [Bool.cond_eq_ite,Nat.beq_eq,e]

/-- The label index records the source layer even for reflections. -/
theorem sum_layer (w : ℕ) (s : ZMod 3) :
    (∑ i : H, if i • (0 : ZMod 3) = s then wA w (idx i) else 0) = classSum w s.val 18 := by
  rw [classSum_eq]
  apply sum_bij (fun i _ => idx i)
  · exact fun i _ => mem_range.mpr (idx_lt i)
  · exact fun _ _ _ _ h => idx_injective h
  · intro l hl
    obtain ⟨i,rfl⟩ := idx_surj l (mem_range.mp hl)
    exact ⟨i,mem_univ _,rfl⟩
  · intro i _
    rw [src_idx]

variable {x w : ℕ}

theorem cell_shape (h : cellOK 24576 x w = true) : shapeOK x = true := by
  simp only [cellOK, Bool.and_eq_true] at h
  exact h.1.1.1.1

theorem cell_sum (h : cellOK 24576 x w = true) (s : ZMod 3) :
    (∑ i : H, if i • (0 : ZMod 3) = s then wA w (idx i) else 0) = 24576 := by
  rw [sum_layer]
  simp only [cellOK, Bool.and_eq_true, Nat.beq_eq] at h
  have hs := ZMod.val_lt s
  rcases show s.val = 0 ∨ s.val = 1 ∨ s.val = 2 by omega with e|e|e <;> rw [e]
  · exact h.1.1.1.2
  · exact h.1.1.2
  · exact h.1.2

theorem cell_weight (h : cellOK 24576 x w = true) {l : ℕ} (hl : l < 18) :
    wA w l < 24576 ∧ (wA w l = 0 → zeroOK x w l = true) := by
  rw [cellOK, Bool.and_eq_true] at h
  have e := Fan.allBelow_spec h.2 hl
  simp only [Bool.cond_eq_ite, Nat.beq_eq] at e
  split at e
  · rename_i hz
    exact ⟨by omega,fun _ => e⟩
  · rename_i hn
    exact ⟨Nat.blt_eq.mp e,fun h => (hn h).elim⟩

theorem cell_lt (h : cellOK 24576 x w = true) (i : H) : wA w (idx i) < 24576 :=
  (cell_weight h (idx_lt i)).1

theorem cell_zero (h : cellOK 24576 x w = true) (i : H) (hz : wA w (idx i) = 0) :
    zeroOK x w (idx i) = true := (cell_weight h (idx_lt i)).2 hz

theorem shape_Wt : shapeOK (TabV 10523) = true := by decide +kernel

theorem shape_Y0 : shapeOK (TabV 10522) = true := by decide +kernel

private theorem decode_point (c i : ℕ) (z : Z6)
    (h : Z6.beq (wV (TabV c) i) z = true) :
    point (TabV c) i = z.eval / 18 := by
  rw [point,Z6.eval_of_beq h]

theorem mass_Wt (y : ℂ) : mass (TabV 10523) y = ind Wt y := by
  have hm : wM (TabV 10523) - 2 = 1 := by decide +kernel
  have h0 : point (TabV 10523) 0 = 0 := by
    rw [decode_point _ _ .zero (by decide +kernel), Z6.eval_zero, zero_div]
  have h1 : point (TabV 10523) 1 = 1 := by
    rw [decode_point _ _ (Z6.smul 18 .one) (by decide +kernel)]
    norm_num
  have h2 : point (TabV 10523) 2 = mid := by
    rw [decode_point _ _ (Z6.smul 9 (.add .one (.rot 1 .one))) (by decide +kernel)]
    norm_num [mid]
    ring
  rw [mass,hm,sum_range_one]
  exact congrArg (fun T => ind T y) (by rw [h0,h1,h2]; rfl)

theorem mass_Y0 (y : ℂ) :
    mass (TabV 10522) y =
      ind (tri (cr:ℂ) 2 (1+U)) y + ind (tri (cr:ℂ) (1+U) (-(U^5))) y := by
  have hm : wM (TabV 10522) - 2 = 2 := by decide +kernel
  have h0 : point (TabV 10522) 0 = (cr:ℂ) := by
    rw [decode_point _ _ Cz (by decide +kernel), Cz_eval]
    ring
  have h1 : point (TabV 10522) 1 = 2 := by
    rw [decode_point _ _ (Z6.smul 36 .one) (by decide +kernel)]
    norm_num
  have h2 : point (TabV 10522) 2 = 1 + U := by
    rw [decode_point _ _ (Z6.smul 18 (.add .one (.rot 1 .one))) (by decide +kernel)]
    norm_num
  have h3 : point (TabV 10522) 3 = -(U^5) := by
    rw [decode_point _ _ (Z6.neg (.smul 18 (.rot 5 .one))) (by decide +kernel)]
    norm_num
    ring
  rw [mass,hm,sum_range_succ,sum_range_one]
  norm_num only [h0,h1,h2,h3]

end Existence.Nine
