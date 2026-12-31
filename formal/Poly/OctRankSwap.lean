module

public import Poly.OctRankScan
public import Poly.OctRankCheck

@[expose] public section

/-! Transfer the symbolic checks to the actual path. -/

namespace Poly.HexStrip.Rows.Oct

abbrev P := List Signed

def path (w : W) (i : Dir) (f r : Bool) : P :=
  (if r then w.reverse else w).map (letter i f)

noncomputable def testForm (a b : Bool) (θ : ℕ → F) (u : W) := ev θ (dual a b u)

theorem testForm_bound (a b : Bool) (θ : ℕ → F) : Bound 5 (testForm a b θ) := by
  intro u hu
  simp [testForm, dual, hu.not_ge]

def variation (h : W → F) (i : Dir) (u v x : W) :=
  h (u ++ i :: (x ++ v)) + h (u ++ x ++ i :: v)

private theorem dual_lt (a b : Bool) (u : W) : dual a b u < 2^9 := by
  unfold dual
  dsimp only
  split
  · exact Nat.mod_lt _ (by decide)
  · decide

private theorem probe_lt (a b : Bool) (i : Dir) (u v x : W) :
    probe a b i u v x < 2^9 :=
  Nat.xor_lt_two_pow (dual_lt _ _ _) (dual_lt _ _ _)

private theorem variation_bound (h : W → F) (hh : Bound 5 h) (i : Dir) (u v : W) :
    Bound (4 - (u.length + v.length)) (variation h i u v) := by
  intro x hx
  unfold variation
  rw [hh, hh, add_zero] <;> simp only [List.length_append, List.length_cons] <;> omega

structure Ready (a b : Bool) (θ : ℕ → F) (w : W) : Prop where
  one : θ 0 = 1
  nonzero : ∀ c ∈ w, c ≠ 0
  form : ∀ u : W, (∀ c ∈ u, c ≠ 0) → u.length ≤ 4 →
    sub w u = ev θ (normal a b u)

private theorem act_column {a b : Bool} {θ : ℕ → F} {w : W} (hw : Ready a b θ w)
    (i : Dir) (f r : Bool) (u v : W) :
    act powers (path w i f r) (variation (testForm a b θ) i u v) =
      ev (quad θ) (column a b (4 - (u.length + v.length)) i f r u v) := by
  have h0 := variation_bound _ (testForm_bound a b θ) i u v
  let n := 4 - (u.length + v.length)
  let h (x : W) := variation (testForm a b θ) i u v (if r then x.reverse else x)
  have hh : Bound n h := by
    intro x hx
    apply h0
    cases r <;> simpa using hx
  have e : act powers (path w i f r) (variation (testForm a b θ) i u v) =
      act (rule i f) w h := by
    rw [path, act_map]
    cases r
    · rfl
    · exact act_reverse i f w _
  rw [e, act_scan i f w hw.nonzero n h hh, column, ev_xorMap]
  apply congrArg List.sum
  apply List.map_congr_left
  intro p hp
  obtain ⟨hn, hl⟩ := scan_mem _ n p hp
  have hl' : p.1.length ≤ 4 := le_trans hl (Nat.sub_le _ _)
  have hy : normal a b p.1 < 2^33 := Nat.mod_lt _ (by decide)
  rw [hw.form _ hn hl', ev_mix θ hw.one (probe_lt ..) hy, mul_comm,
    probe, ev_xor]
  rfl


noncomputable def residual (a b : Bool) (θ : ℕ → F) (i : Dir) : F :=
  ev (quad θ) (column a b 4 i false false [] [])

theorem ready_variation {a b : Bool} {θ : ℕ → F} {w : W} (hw : Ready a b θ w)
    (i : Dir) (f r : Bool) (u v : W) :
    act powers (path w i f r) (variation (testForm a b θ) i u v) =
      if u = [] ∧ v = [] then residual a b θ i else 0 := by
  by_cases h : u.length + v.length ≤ 3
  · rw [act_column hw, checked_column _ _ _ _ _ _ _ h]
    split
    · rfl
    · exact ev_zero _
  · have h' : ¬(u = [] ∧ v = []) := by
      rintro ⟨rfl, rfl⟩
      exact h (by decide)
    rw [ite_eq_right h']
    apply act_zero
    intro x
    cases x with
    | nil => simp [variation, CharTwo.add_self_eq_zero]
    | cons c x =>
      apply variation_bound _ (testForm_bound a b θ)
      rw [List.length_cons]
      omega

end Poly.HexStrip.Rows.Oct
