module
public import Hepta.FinePrefix

@[expose] public section
namespace Hepta.Fine
open Petal

def allowed (n k : ℕ) (r : Bool) (q : ℕ) :=
  let x := count n q.testBit r false k
  decide (x≤1) && x==count n q.testBit r true k

def grow (n : ℕ) (r : Bool) : ℕ → List ℕ
  | 0 => [0]
  | k+1 => ((grow n r k).flatMap (extend n k)).filter (fun q => k<2 || allowed n (k-1) r q)

def value (n q : ℕ) (r : Bool) :=
  pack (fun k => count n q.testBit r false k == 1) n

def options (n : ℕ) :=
  [false,true].flatMap fun r =>
    ((grow n r n).filter (fun q =>
      n==0 || (allowed n 0 r q && allowed n (n-1) r q))).map (fun q => (q,value n q r))

variable {n q k : ℕ} {r : Bool}

theorem fits_at (h : fits n q r) (hk : k<n) : allowed n k r q :=
  List.all_eq_true.mp h k (List.mem_range.mpr hk)

theorem appears (h : fits n q r) (hk : k≤n) : chunk n q k ∈ grow n r k := by
  induction k with
  | zero => simp [grow,chunk]
  | succ k ih =>
    rw [grow,List.mem_filter]
    refine ⟨List.mem_flatMap.mpr ⟨_,ih (by omega),extend_mem ..⟩,?_⟩
    by_cases hl : k<2
    · simp [hl]
    have h₁ := fits_at h (show k-1<n by omega)
    simp only [allowed,chunk_count (n:=n) (k:=k) (by omega) (by omega : 2≤k),
      Bool.or_eq_true] at h₁ ⊢
    exact .inr h₁

theorem complete (n : ℕ) : Complete n (options n) := by
  intro q hq
  rw [tableCheck,List.all_eq_true]
  intro r hr
  by_cases hf : fits n q r
  · rw [hf,Bool.not_true,Bool.false_or,List.any_eq_true]
    have hp := appears hf (le_refl n)
    rw [chunk_full hq] at hp
    have hh : (n==0 || (allowed n 0 r q && allowed n (n-1) r q)) := by
      by_cases hn : n=0
      · simp [hn]
      rw [Bool.or_eq_true,Bool.and_eq_true]
      exact .inr ⟨fits_at hf (by omega),fits_at hf (by omega)⟩
    refine ⟨(q,value n q r),List.mem_flatMap.mpr ⟨r,hr,List.mem_map.mpr
      ⟨q,List.mem_filter.mpr ⟨hp,hh⟩,rfl⟩⟩,?_⟩
    simp only [beq_iff_eq,Bool.and_eq_true,List.all_eq_true,true_and]
    intro k hk
    have hk := List.mem_range.mp hk
    have hc := fits_at hf hk
    rw [allowed,Bool.and_eq_true,decide_eq_true_eq] at hc
    rw [value,pack_get _ _ _ hk]
    generalize count n q.testBit r false k=t at hc ⊢
    have := hc.1
    rcases (show t=0 ∨ t=1 by omega) with rfl|rfl <;> rfl
  simp [hf]

end Hepta.Fine
