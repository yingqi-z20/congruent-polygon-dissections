module

public import Poly.OctRankProfileStep

@[expose] public section

/-! Fix the sign and reading direction of the word. After this normalization
the only free quadratic coefficients are those at 12 and 23. -/

namespace Poly.HexStrip.Rows.Oct.ProfileProof

private def bits : ℕ → F × F
  | 0 => (0, 0)
  | 1 => (1, 0)
  | 2 => (0, 1)
  | _ => (1, 1)

private theorem bits_succ (n : ℕ) :
    bits ((n + 1) % 4) = ((bits (n % 4)).1 + 1, (bits (n % 4)).2 + (bits (n % 4)).1) := by
  rw [← Nat.mod_add_mod]
  have h := Nat.mod_lt n (show 0 < 4 by decide)
  generalize n % 4 = i at *
  interval_cases i <;> decide

private theorem pair (w : Word) (c : Dir) :
    (sub w [c], sub w [c,c]) = bits (w.count c % 4) := by
  induction w with
  | nil => rfl
  | cons d w ih =>
    by_cases h : d = c
    · subst d
      rw [List.count_cons_self, bits_succ, ← ih, sub, sub_nil, sub]
      simp
    · rw [List.count_cons_of_ne h, ← ih, sub, sub_nil, sub]
      simp [h]

private theorem snoc (w : Word) (a b c : Dir) :
    sub (w ++ [c]) [a,b] = sub w [a,b] + if c = b then sub w [a] else 0 := by
  induction w with
  | nil => simp [sub]
  | cons d w ih =>
    have he : sub (w ++ [c]) [b] = sub w [b] + if c = b then 1 else 0 := by
      clear ih
      induction w with
      | nil => simp [sub]
      | cons d w ih =>
        rw [List.cons_append, sub, sub, ih, sub_nil, sub_nil]
        ac_rfl
    rw [List.cons_append, sub, ih, he, sub, sub, sub_nil]
    by_cases h : d = a <;> by_cases k : c = b <;> simp [h, k]
    ac_rfl

private theorem reverse_pair (w : Word) (a b : Dir) :
    sub w.reverse [a,b] = sub w [b,a] := by
  induction w with
  | nil => rfl
  | cons c w ih =>
    have he : sub w.reverse [a] = sub w [a] := by
      have h := pair w.reverse a
      rw [List.count_reverse, ← pair] at h
      exact congrArg Prod.fst h
    rw [List.reverse_cons, snoc, ih, he, sub]

private def Counts (w : Word) : Prop :=
  w.count 1 % 4 = 3 ∧ w.count 2 % 4 = 2 ∧ w.count 3 % 4 = 1

private theorem flip (w : Word) (hw : Profile w) :
    ∃ f : Bool, Counts (twist w f false) := by
  rcases hw with ⟨_, h2, ⟨h1, h3⟩ | ⟨h1, h3⟩⟩
  · exact ⟨false, by simpa [twist, Counts] using And.intro h1 (And.intro h2 h3)⟩
  · have h := w.count_map_of_injective (fun d => -d) (by decide)
    have hc1 : (w.map (fun d => -d)).count 1 = w.count 3 := h 3
    have hc2 : (w.map (fun d => -d)).count 2 = w.count 2 := h 2
    have hc3 : (w.map (fun d => -d)).count 3 = w.count 1 := h 1
    exact ⟨true, by simp [twist, Counts, hc1, hc2, hc3, h1, h2, h3]⟩

private theorem orient (w : Word) (hw : Profile w) :
    ∃ f r : Bool, Counts (twist w f r) ∧ sub (twist w f r) [1,3] = 0 := by
  obtain ⟨f, hc⟩ := flip w hw
  let v := twist w f false
  by_cases h13 : sub v [1,3] = 0
  · exact ⟨f, false, hc, h13⟩
  have h1 : sub v [1] = 1 := congrArg Prod.fst ((pair v 1).trans (congrArg bits hc.1))
  have h3 : sub v [3] = 1 := congrArg Prod.fst ((pair v 3).trans (congrArg bits hc.2.2))
  have hp : sub v [1] * sub v [3] = sub v [1,3] + (sub v [3,1] + 0) :=
    product v [1] [3]
  have hbit : ∀ x : F, x = 0 ∨ x = 1 := by decide
  rw [h1, h3, (hbit _).resolve_left h13, add_zero, one_mul] at hp
  refine ⟨f, true, ?_⟩
  rw [show twist w f true = v.reverse by simp [twist, v], reverse_pair]
  exact ⟨by simpa [Counts, v] using hc, (add_left_cancel (hp.symm.trans (add_zero 1).symm))⟩

structure Low (w : Word) (a b : Bool) (θ : ℕ → F) : Prop where
  one : Fits w a b θ [1]
  two : Fits w a b θ [2]
  three : Fits w a b θ [3]
  one_one : Fits w a b θ [1,1]
  one_two : Fits w a b θ [1,2]
  one_three : Fits w a b θ [1,3]
  two_two : Fits w a b θ [2,2]
  two_three : Fits w a b θ [2,3]
  three_three : Fits w a b θ [3,3]

private theorem constant {w p : Word} {a b : Bool} {θ : ℕ → F} (hθ : θ 0 = 1)
    (t : Bool) (h : sub w p = if t then 1 else 0)
    (hm : normal a b p = if t then 1 else 0) : Fits w a b θ p := by
  unfold Fits
  rw [h, hm]
  cases t <;> simp [hθ]

theorem low_exists (w : Word) (hw : Profile w) :
    ∃ f r a b : Bool, (∀ c ∈ twist w f r, c ≠ 0) ∧
      ∀ θ : ℕ → F, θ 0 = 1 → Low (twist w f r) a b θ := by
  obtain ⟨f, r, hc, h13⟩ := orient w hw
  let v := twist w f r
  have h1 := (pair v 1).trans (congrArg bits hc.1)
  have h2 := (pair v 2).trans (congrArg bits hc.2.1)
  have h3 := (pair v 3).trans (congrArg bits hc.2.2)
  have hbit : ∀ x : F, ∃ t : Bool, x = if t then 1 else 0 := by decide
  obtain ⟨a, ha⟩ := hbit (sub v [1,2])
  obtain ⟨b, hb⟩ := hbit (sub v [2,3])
  refine ⟨f, r, a, b, ?_, ?_⟩
  · intro d hd
    obtain ⟨c, hc', rfl⟩ := List.mem_map.mp hd
    have hcw : c ∈ w := by cases r <;> simpa using hc'
    have hneg : ∀ c : Dir, c ≠ 0 → -c ≠ 0 := by decide
    cases f
    · exact hw.1 c hcw
    · exact hneg _ (hw.1 c hcw)
  · intro θ hθ
    refine ⟨constant hθ true (congrArg Prod.fst h1) ?_,
      constant hθ false (congrArg Prod.fst h2) ?_,
      constant hθ true (congrArg Prod.fst h3) ?_,
      constant hθ true (congrArg Prod.snd h1) ?_,
      constant hθ a ha ?_, constant hθ false h13 ?_,
      constant hθ true (congrArg Prod.snd h2) ?_,
      constant hθ b hb ?_, constant hθ false (congrArg Prod.snd h3) ?_⟩
    all_goals cases a <;> cases b <;> rfl

end Poly.HexStrip.Rows.Oct.ProfileProof
