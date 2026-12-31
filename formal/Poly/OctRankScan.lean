module

public import Poly.OctRankAction

@[expose] public section

/-! Justification of the finite substitution scan. A subsequence records
the positions where a nonconstant term was chosen. Terms exceeding the
remaining degree bound can be discarded before the next multiplication. -/

namespace Poly.HexStrip.Rows.Oct

variable {α β : Type}

private theorem flatSum (l : List α) (k : α → List β) (g : β → F) :
    ((l.flatMap k).map g).sum = (l.map (fun x => ((k x).map g).sum)).sum := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.flatMap_cons, List.map_append, List.sum_append, ih]
    rfl

private theorem filterSum (l : List α) (p : α → Bool) (g : α → F)
    (h : ∀ a, p a = false → g a = 0) :
    ((l.filter p).map g).sum = (l.map g).sum := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    cases ha : p a <;> simp [ha, ih, h]

private def see (R : Dir → List W) (n : ℕ) (s h : W → F) : F :=
  ((scan R n).map (fun p => s p.1 * h p.2)).sum

private theorem see_succ (R : Dir → List W) (n : ℕ) (s h : W → F)
    (hh : Bound (n+1) h) :
    see R (n+1) s h = s [] * h [] +
      (digits.map (fun d => ((R d).map (fun x =>
        see R n (fun u => s (d :: u)) (fun y => h (x ++ y)))).sum)).sum := by
  unfold see
  rw [scan, List.map_cons, List.sum_cons, flatSum]
  congr 1
  apply congrArg List.sum
  apply List.map_congr_left
  intro d _
  rw [flatSum]
  apply congrArg List.sum
  apply List.map_congr_left
  intro x _
  rw [List.map_map, filterSum]
  · rfl
  · intro p hp
    simp only [decide_eq_false_iff_not, not_le] at hp
    simp [hh _ (by simpa using hp : n+1 < (x ++ p.2).length)]

private theorem see_zero (R : Dir → List W) (n : ℕ) (h : W → F) :
    see R n (fun _ => 0) h = 0 := by
  simp [see]

private def offset (c : Dir) (w : W) : W → F
  | [] => 0
  | d :: u => if c = d then sub w u else 0

private theorem see_step (R : Dir → List W) (n : ℕ) (c : Dir) (w : W) (hc : c ≠ 0)
    (h : W → F) (hh : Bound (n+1) h) :
    see R (n+1) (sub (c :: w)) h = see R (n+1) (sub w) h +
      ((R c).map (fun x => see R n (sub w) (fun y => h (x ++ y)))).sum := by
  have e : sub (c :: w) = fun u => sub w u + offset c w u := by
    funext u
    cases u with
    | nil => cases w <;> simp [offset, sub]
    | cons d u => rfl
  have add : see R (n+1) (sub (c :: w)) h = see R (n+1) (sub w) h +
      see R (n+1) (offset c w) h := by
    simp only [e, see, add_mul, List.sum_map_add]
  rw [add, see_succ R n (offset c w) h hh]
  fin_cases c
  · exact (hc rfl).elim
  all_goals norm_num [digits, offset, see_zero]


theorem act_scan (i : Dir) (f : Bool) (w : W) (hw : ∀ c ∈ w, c ≠ 0)
    (n : ℕ) (h : W → F) (hh : Bound n h) :
    act (rule i f) w h =
      ((scan (rule i f) n).map (fun p => sub w p.1 * h p.2)).sum := by
  change _ = see _ n (sub w) h
  induction w generalizing n h with
  | nil =>
    cases n with
    | zero => simp [act, see, scan, sub]
    | succ n => rw [see_succ _ _ _ _ hh]; simp [act, sub, see_zero]
  | cons c w ih =>
    obtain ⟨hc, hw⟩ := List.forall_mem_cons.mp hw
    cases n with
    | zero =>
      change act (fun c => powers (letter i f c)) _ _ = _
      rw [← act_map, act_delta]
      · simp [see, scan, sub]
      · intro x hx
        exact hh _ (List.length_pos_iff.mpr hx)
    | succ n =>
      rw [see_step _ _ c w hc _ hh, act, ih hw _ _ hh]
      congr 1
      apply congrArg List.sum
      apply List.map_congr_left
      intro x hx
      apply ih hw
      intro y hy
      have hpos := List.length_pos_iff.mpr (powers_mem _ _ hx).1
      apply hh
      rw [List.length_append]
      omega

theorem scan_mem (R : Dir → List W) (n : ℕ) (p : W × W) (hp : p ∈ scan R n) :
    (∀ c ∈ p.1, c ≠ 0) ∧ p.1.length ≤ n := by
  induction n generalizing p with
  | zero =>
    simp [scan] at hp
    simp [hp]
  | succ n ih =>
    rw [scan, List.mem_cons] at hp
    rcases hp with rfl|hp
    · simp
    obtain ⟨c, hc, hp⟩ := List.mem_flatMap.mp hp
    obtain ⟨x, _, hp⟩ := List.mem_flatMap.mp hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    obtain ⟨ht, hl⟩ := ih _ (List.mem_filter.mp hq).1
    have hc0 : c ≠ 0 := by
      simp [digits] at hc
      rcases hc with rfl|rfl|rfl <;> decide
    exact ⟨List.forall_mem_cons.mpr ⟨hc0, ht⟩, Nat.succ_le_succ hl⟩

end Poly.HexStrip.Rows.Oct
