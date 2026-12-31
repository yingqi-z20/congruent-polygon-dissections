module

public import Existence.Nine.RecordBase

/-! Sum the two endpoints of every edge, all the edges at a label, and
all the nonzero labels of every checked chamber. -/

@[expose] public section
noncomputable section

namespace Existence.Nine.Record
open Table Finset Records

def column (f : Nat → Entry) (y : ℂ) (c l : ℕ) : Score :=
  ∑ k ∈ range 8, ∑ t ∈ range 2, score y (f (code c k l t))

theorem src_column (n : ℕ) (v : ℕ → ℕ) (y : ℂ) (c l : ℕ)
    (hm : wM (v c) ≤ 8) (hl : l < 32) :
    column (srcRec n (n+1) v) y c l =
      if l = 0 then
        if c < n ∨ c = n+1 then row (v c) Z6.zero (if c = n+1 then -1 else 1) y
        else 0
      else 0 := by
  unfold column
  rw [sum_congr rfl (fun k hk => src_pair n v y c k l (mem_range.mp hk) hl)]
  by_cases h : l = 0
  · by_cases hc : c < n ∨ c = n+1
    · simp only [h, hc, ite_true]
      apply row_sum _ hm
    · simp [h, hc]
  · simp [h]

theorem tgt_column (n bb : ℕ) (v w : ℕ → ℕ) (y : ℂ) (c l : ℕ)
    (hm : wM (v c) ≤ 8) (hc : c ≤ n) (hl : l < 32) :
    column (tgtRec n bb v w) y c l =
      if c = n then
        if l = 0 then row (v c) Z6.zero (-(bb:ℤ)) y else 0
      else
        if l < 18 ∧ 0 < wA (w c) l then row (v c) (labelV l) (wA (w c) l) y else 0 := by
  unfold column
  rw [sum_congr rfl (fun k hk => tgt_pair n bb v w y c k l hc (mem_range.mp hk) hl)]
  by_cases hb : c = n
  · by_cases h0 : l = 0
    · simp only [ite_eq_left hb, ite_eq_left h0]
      apply row_sum _ hm
    · simp [hb,h0]
  · by_cases h0 : l < 18 ∧ 0 < wA (w c) l
    · simp only [ite_eq_right hb, ite_eq_left h0]
      apply row_sum _ hm
    · simp [hb,h0]

def tally (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => Nat.add (tally f n) (f n)

theorem tally_eq (f : ℕ → ℕ) (n : ℕ) : tally f n = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp [tally]
  | succ n ih => rw [tally, Nat.add_eq, ih, sum_range_succ]

def simple (x : ℕ) : ℕ := Nat.mul (wM x) 2

def weighted (x w : ℕ) : ℕ :=
  tally (fun l => bif Nat.blt 0 (wA w l) then simple x else 0) 18

theorem tgt_inner (n bb : ℕ) (v w : ℕ → ℕ) (y : ℂ) (c : ℕ)
    (hm : wM (v c) ≤ 8) (hc : c < n) :
    (∑ l ∈ range 32, column (tgtRec n bb v w) y c l) =
      (weighted (v c) (w c), ∑ l ∈ range 18, (wA (w c) l : ℤ) * edges (v c) (labelV l) y) := by
  rw [← sum_subset (show range 18 ⊆ range 32 from range_mono (by decide)) (by
    intro l hl hn
    rw [tgt_column _ _ _ _ _ _ _ hm hc.le (mem_range.mp hl)]
    simp [hc.ne, (mt mem_range.mpr hn)])]
  rw [sum_congr rfl (fun l hl => tgt_column n bb v w y c l hm hc.le
    ((mem_range.mp hl).trans (by decide)))]
  apply Prod.ext
  · simp only [Prod.fst_sum, weighted, tally_eq, Bool.cond_eq_ite, Nat.blt_eq]
    apply sum_congr rfl
    intro l hl
    by_cases ha : 0 < wA (w c) l <;>
      simp [hc.ne, mem_range.mp hl, ha, row, simple]
  · simp only [Prod.snd_sum]
    apply sum_congr rfl
    intro l hl
    by_cases ha : wA (w c) l = 0
    · simp [hc.ne, ha]
    · simp [hc.ne, mem_range.mp hl, Nat.pos_of_ne_zero ha, row]


/-- How many records a complete pass must visit, by summing the checked
widths. Counting is blocked solely to keep kernel reduction shallow. -/
def inventory (f : Nat → Nat) : ℕ :=
  Nat.add (tally (fun i => tally (fun j => f (Nat.add (Nat.mul i 256) j)) 256) 41)
    (tally (fun j => f (Nat.add 10496 j)) 26)

theorem inventory_eq (f : Nat → Nat) : inventory f = ∑ c ∈ range 10522, f c := by
  rw [show 10522 = 41 * 256 + 26 by decide, sum_range_add, blocks]
  simp only [inventory, tally_eq, Nat.add_eq, Nat.mul_eq]

theorem src_inner (n : ℕ) (v : ℕ → ℕ) (y : ℂ) (c : ℕ)
    (hm : wM (v c) ≤ 8) :
    (∑ l ∈ range 32, column (srcRec n (n+1) v) y c l) =
      if c < n ∨ c = n+1 then row (v c) Z6.zero (if c = n+1 then -1 else 1) y
      else 0 := by
  rw [sum_congr rfl (fun l hl => src_column n v y c l hm (mem_range.mp hl))]
  rw [sum_ite_eq', ite_eq_left (mem_range.mpr (by decide))]

theorem src_total (n : ℕ) (v : ℕ → ℕ) (y : ℂ)
    (hm : ∀ c < n, wM (v c) ≤ 8) (hm1 : wM (v n) ≤ 8) (hm2 : wM (v (n+1)) ≤ 8) :
    ∑ r ∈ range ((n+2)*512), score y (srcRec n (n+1) v r) =
      ((∑ c ∈ range n, simple (v c)) + simple (v (n+1)),
       (∑ c ∈ range n, edges (v c) Z6.zero y) - edges (v (n+1)) Z6.zero y) := by
  rw [block_sum]
  change (∑ c ∈ range (n+2), ∑ l ∈ range 32, column (srcRec n (n+1) v) y c l) = _
  rw [sum_range_succ, sum_range_succ, src_inner n v y n hm1, src_inner n v y (n+1) hm2]
  have h : (∑ c ∈ range n, ∑ l ∈ range 32, column (srcRec n (n+1) v) y c l) =
      ∑ c ∈ range n, row (v c) Z6.zero 1 y := by
    apply sum_congr rfl
    intro c hc
    have hc' := mem_range.mp hc
    rw [src_inner n v y c (hm c hc')]
    simp [hc', show c ≠ n+1 by omega]
  rw [h]
  apply Prod.ext <;> simp [Prod.fst_sum, Prod.snd_sum, row, simple, sub_eq_add_neg]

theorem tgt_total (n bb : ℕ) (v w : ℕ → ℕ) (y : ℂ)
    (hm : ∀ c < n, wM (v c) ≤ 8) (hm1 : wM (v n) ≤ 8) :
    ∑ r ∈ range ((n+1)*512), score y (tgtRec n bb v w r) =
      ((∑ c ∈ range n, weighted (v c) (w c)) + simple (v n),
       (∑ c ∈ range n, ∑ l ∈ range 18, (wA (w c) l : ℤ) * edges (v c) (labelV l) y) -
        (bb:ℤ) * edges (v n) Z6.zero y) := by
  rw [block_sum]
  change (∑ c ∈ range (n+1), ∑ l ∈ range 32, column (tgtRec n bb v w) y c l) = _
  rw [sum_range_succ]
  rw [sum_congr rfl (fun c hc => tgt_inner n bb v w y c (hm c (mem_range.mp hc)) (mem_range.mp hc))]
  rw [sum_congr rfl (fun l hl => tgt_column n bb v w y n l hm1 le_rfl (mem_range.mp hl))]
  simp only [ite_true, sum_ite_eq', ite_eq_left (mem_range.mpr (show 0 < 32 by decide))]
  apply Prod.ext <;> simp [Prod.fst_sum, Prod.snd_sum, row, simple, sub_eq_add_neg]

theorem src_bound (n : ℕ) (v : ℕ → ℕ) (r : ℕ) (h : (srcRec n (n+1) v r).isSome) :
    r < (n+2)*512 := by
  by_contra hn
  have hn' : n+1 < Nat.shiftRight r 9 := by rw [shift9]; omega
  simp only [srcRec, Bool.cond_eq_ite, Bool.and_eq_true, Bool.or_eq_true, Nat.blt_eq,
    Nat.beq_eq] at h
  split at h
  · rename_i ht
    have := ht.1.1.1
    omega
  · contradiction

theorem tgt_bound (n bb : ℕ) (v w : ℕ → ℕ) (r : ℕ) (h : (tgtRec n bb v w r).isSome) :
    r < (n+1)*512 := by
  by_contra hn
  have hn' : ¬Nat.shiftRight r 9 ≤ n := by rw [shift9]; omega
  simp only [tgtRec, Bool.cond_eq_ite, Bool.and_eq_true, Nat.ble_eq, hn', false_and, ite_false] at h
  contradiction
end Existence.Nine.Record
