module

public import Existence.Nine.Defs
public import Existence.Winding.Records

/-! Reconstruct endpoint sums from the sorted entries. Keep both the number
of valid records and the sum of their signed contributions. Matching the
first component against the lengths of the checked chunks rules out omissions.
Neither injectivity of the sorting key nor a trusted permutation is needed. -/

@[expose] public section
noncomputable section

namespace Existence.Nine.Record
open Table Finset Records

abbrev Key := Bool × Z6
abbrev Entry := Option (Key × Nat × SZ)
abbrev Segments := List (List Nat × (Nat × Key × SZ))
abbrev Score := ℕ × ℤ

def value (y : ℂ) (a : Key) := Gf a.1 (a.2.eval / 18) y

theorem value_eq (y : ℂ) (a b : Key) (h : keyEq a b = true) : value y a = value y b := by
  simp only [keyEq, Bool.and_eq_true, beq_iff_eq] at h
  rw [value, value, h.1, Z6.eval_of_beq h.2]

def score (y : ℂ) : Entry → Score
  | none => 0
  | some (key, _, a) => (1, a.val * value y key)

theorem score_file (y : ℂ) (e : Bool) (n : Z6) (a : SZ) :
    score y (file e n a) = (1, a.val * Gf e (n.eval / 18) y) := by
  have hb : (n.bar.eval / 18) = (starRingEnd ℂ) (n.eval / 18) := by
    rw [Z6.eval_bar, map_div₀, map_ofNat]
  simp only [file, Bool.cond_eq_ite]
  split
  · rename_i h
    have hz := Gf_real (e := e) (hb.symm.trans (by rw [← Z6.eval_of_beq h])) y
    simp [score, hz]
  · split
    · rfl
    · simp only [score, value, SZ.val_neg, hb, Gf_conj, neg_mul_neg]

/-- An arbitrary exhaustive upper bound on record identifiers suffices. -/
theorem exhaustive (f : Nat → Entry) (N : ℕ) (hN : ∀ r, (f r).isSome → r < N)
    (L : Segments) (hL : Chain keyEq f (0, (false, Z6.zero), SZ.zero) L)
    (hend : (last (0, (false, Z6.zero), SZ.zero) L).2.2.val = 0)
    (y : ℂ) (q : ℤ) (n : ℕ) (hle : n ≤ (L.map Prod.fst).flatten.length)
    (hs : ∑ r ∈ range N, score y (f r) = (n,q)) : q = 0 := by
  have hg := chain_good (value y) (value_eq y) _ _ hL
  let R := (range N).filter (fun r => (f r).isSome)
  have hr : R.card ≤ (L.map Prod.fst).flatten.length := by
    have hcard : R.card = n := by
      have h := congrArg Prod.fst hs
      simp only [Prod.fst_sum] at h
      rw [card_filter, ← h]
      apply sum_congr rfl
      intro r _
      cases hf : f r <;> simp [score]
    exact hcard.le.trans hle
  have hm (r) (h : r ∈ (L.map Prod.fst).flatten) : r ∈ R :=
    mem_filter.mpr ⟨mem_range.mpr (hN r (hg.some r h)), hg.some r h⟩
  have hsnd := congrArg Prod.snd hs
  rw [Prod.snd_sum] at hsnd
  have he (r) : (score y (f r)).2 =
      if (f r).isSome then contrib f (value y) r else 0 := by
    unfold contrib
    cases f r <;> rfl
  have ha := hg.sum
  rw [SZ.val_zero, zero_mul, zero_add, hend, zero_mul] at ha
  simp_rw [he] at hsnd
  rw [← sum_filter, sum_finset_eq_list hg.nodup hm hr, ha] at hsnd
  exact hsnd.symm

theorem blocks {M : Type} [AddCommMonoid M] (n m : ℕ) (f : ℕ → M) :
    ∑ i ∈ range (n*m), f i = ∑ a ∈ range n, ∑ b ∈ range m, f (a*m + b) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.succ_mul, sum_range_add, ih, sum_range_succ]

def code (c k l t : ℕ) := ((c*8+k)*32+l)*2+t

theorem block_sum (N : ℕ) (f : Nat → Score) :
    ∑ r ∈ range (N * 512), f r =
    ∑ c ∈ range N, ∑ l ∈ range 32, ∑ k ∈ range 8, ∑ t ∈ range 2, f (code c k l t) := by
  rw [show N * 512 = N * 8 * 32 * 2 by omega, blocks, blocks, blocks]
  apply sum_congr rfl
  intro c _
  exact sum_comm

theorem shift9 (r : ℕ) : Nat.shiftRight r 9 = r / 512 := by
  rw [Nat.shiftRight_eq, Nat.shiftRight_eq_div_pow]

theorem decode (c k l t : ℕ) (hk : k < 8) (hl : l < 32) (ht : t < 2) :
    Nat.shiftRight (code c k l t) 9 = c ∧ fld (code c k l t) 6 7 = k ∧
    fld (code c k l t) 1 31 = l ∧ Nat.land (code c k l t) 1 = t := by
  have h7 (n : ℕ) : Nat.land n 7 = n % 8 := Nat.and_two_pow_sub_one_eq_mod n 3
  have h31 (n : ℕ) : Nat.land n 31 = n % 32 := Nat.and_two_pow_sub_one_eq_mod n 5
  have h1 (n : ℕ) : Nat.land n 1 = n % 2 := Nat.and_two_pow_sub_one_eq_mod n 1
  simp only [fld, h7, h31, h1, Nat.shiftRight_eq, Nat.shiftRight_eq_div_pow, code]
  norm_num
  omega


/-- The two endpoints of an edge have opposite coefficients. -/
def row (x : Nat) (tr : Z6) (a : ℤ) (y : ℂ) : Score :=
  (wM x * 2, a * edges x tr y)

theorem row_sum (x : Nat) (hm : wM x ≤ 8) (tr : Z6) (a : ℤ) (y : ℂ) :
    (∑ k ∈ range 8, if k < wM x then
      ((2, a * (ep x k 0 tr y - ep x k 1 tr y)) : Score) else 0) = row x tr a y := by
  rw [← sum_filter, show (range 8).filter (fun k => k < wM x) = range (wM x) by
    ext k; simp only [mem_filter, mem_range]; omega]
  apply Prod.ext
  · simp [Prod.fst_sum, row]
  · simp only [Prod.snd_sum, row, edges, mul_sum]

/-- The source decoder visits just label zero of each chamber. The spare index
between the last chamber and the source triangle is deliberately skipped. -/
theorem src_pair (n : ℕ) (v : ℕ → ℕ) (y : ℂ) (c k l : ℕ) (hk : k < 8) (hl : l < 32) :
    (∑ t ∈ range 2, score y (srcRec n (n+1) v (code c k l t))) =
      if l = 0 then
        if c < n ∨ c = n+1 then
          if k < wM (v c) then
            (2, (if c = n+1 then -1 else 1) *
              (ep (v c) k 0 Z6.zero y - ep (v c) k 1 Z6.zero y)) else 0
        else 0
      else 0 := by
  obtain ⟨hc0,hk0,hl0,ht0⟩ := decode c k l 0 hk hl (by decide)
  obtain ⟨hc1,hk1,hl1,ht1⟩ := decode c k l 1 hk hl (by decide)
  rw [sum_range_succ, sum_range_succ, sum_range_zero, zero_add]
  simp only [srcRec, hc0, hk0, hl0, ht0, hc1, hk1, hl1, ht1, Bool.cond_eq_ite,
    Bool.and_eq_true, Bool.or_eq_true, Nat.beq_eq, Nat.blt_eq, show 0 < (2:ℕ) by decide,
    show 1 < (2:ℕ) by decide, and_true]
  by_cases h0 : l = 0
  · by_cases h1 : c < n ∨ c = n+1
    · by_cases h2 : k < wM (v c)
      · have hh : (c < n ∨ c = n+1) ∧ k < wM (v c) ∧ l = 0 := ⟨h1,h2,h0⟩
        have he : Nat.beq c (n+1) = decide (c = n+1) := by rw [Bool.eq_iff_iff, Nat.beq_eq, decide_eq_true_eq]
        simp only [hh, and_true, ite_true, score_file, he, ep,
          Z6.eval_add, Z6.eval_zero, add_zero, unrot, Z6.eval_rot]
        by_cases h3 : c = n+1 <;>
          simp [h3, show Nat.beq 1 0 = false by decide, Prod.mk_add_mk, SZ.val] <;> ring
      · simp [h2, h0, h1, score]
    · simp [h1, h0, score]
  · simp [h0, score]


/-- The target decoder retains positive weights, and one translated-free
comparison polygon with coefficient `-bb`. -/
theorem tgt_pair (n bb : ℕ) (v w : ℕ → ℕ) (y : ℂ) (c k l : ℕ)
    (hc : c ≤ n) (hk : k < 8) (hl : l < 32) :
    (∑ t ∈ range 2, score y (tgtRec n bb v w (code c k l t))) =
      if c = n then
        if l = 0 then
          if k < wM (v c) then
            (2, -(bb : ℤ) * (ep (v c) k 0 Z6.zero y - ep (v c) k 1 Z6.zero y)) else 0
        else 0
      else
        if l < 18 ∧ 0 < wA (w c) l then
          if k < wM (v c) then
            (2, (wA (w c) l : ℤ) *
              (ep (v c) k 0 (labelV l) y - ep (v c) k 1 (labelV l) y)) else 0
        else 0 := by
  obtain ⟨hc0,hk0,hl0,ht0⟩ := decode c k l 0 hk hl (by decide)
  obtain ⟨hc1,hk1,hl1,ht1⟩ := decode c k l 1 hk hl (by decide)
  have he : Nat.beq c n = decide (c = n) := by rw [Bool.eq_iff_iff, Nat.beq_eq, decide_eq_true_eq]
  rw [sum_range_succ, sum_range_succ, sum_range_zero, zero_add]
  simp only [tgtRec, hc0, hk0, hl0, ht0, hc1, hk1, hl1, ht1, he, Bool.cond_eq_ite,
    Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq, hc, show 0 < (2:ℕ) by decide,
    show 1 < (2:ℕ) by decide, and_true, true_and, decide_eq_true_eq]
  by_cases hb : c = n
  · subst c
    by_cases h0 : l = 0
    · by_cases h2 : k < wM (v n)
      · simp [h0, h2, score_file, ep, show Nat.beq 1 0 = false by decide, Prod.mk_add_mk]
        ring
      · simp [h0, h2, score]
    · simp [h0, score]
  · by_cases h0 : l < 18 ∧ 0 < wA (w c) l
    · by_cases h2 : k < wM (v c)
      · simp [hb, h0, h2, score_file, ep, show Nat.beq 1 0 = false by decide, Prod.mk_add_mk]
        ring
      · simp [hb, h2, score]
    · simp [hb, h0, score]
end Existence.Nine.Record
