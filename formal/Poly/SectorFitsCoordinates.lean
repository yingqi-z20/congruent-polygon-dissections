module

public import Poly.SectorEncode

@[expose] public section

/-!
# Coordinates in the two local probe windows

For D5 the integer 5 represents the actual width w. The probes and
delays are within one unit of either endpoint. Adding or subtracting two
such indices therefore preserves their rounded multiple of 5.
-/

noncomputable section
namespace Poly.Lift.Restrict.Window

variable {K : Kind} {u w : ℝ} {i j : ℕ} {c : Bool} {p : ℕ × ℕ}

/-- Indices within one unit of either end of the sweep. -/
def Near (n i : ℕ) : Prop := i = 0 ∨ i = 1 ∨ i = n-1 ∨ i = n

theorem w_pos (K : Kind) : 1 ≤ K.w := by cases K <;> decide

theorem Near.le (h : Near K.w i) : i ≤ K.w := by
  have := w_pos K
  unfold Near at h
  omega

theorem Near.compl (h : Near K.w i) : Near K.w (K.w-i) := by
  have := w_pos K
  unfold Near at *
  omega

theorem near_actor {U : State} {a : Actor} (hU : U ∈ states K) (ha : a ∈ U) :
    Near K.w a.2.1 := by
  have h := shift_index hU ha
  unfold Near
  tauto

theorem near_probe (h : p ∈ probes K.w c) : Near K.w p.1 ∧ Near K.w p.2 := by
  cases c <;> simp only [probes,ite_true,Bool.false_eq_true,ite_false,List.mem_cons,
    List.not_mem_nil,or_false] at h <;> rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [Near]

theorem coord_add_width (hs : Scale K w u) (i : ℕ) :
    coord K w u (i+K.w) = coord K w u i + w := by
  by_cases h : K = .D5
  · subst K
    have e : (i + 5 + 2)/5 = (i+2)/5 + 1 := by omega
    simp only [coord,Kind.w,e,Nat.cast_add,Nat.cast_ofNat,Nat.cast_one]
    ring
  · rw [hs.regular h,hs.regular h,Nat.cast_add,add_mul,
      hs.width.resolve_right (fun he => h he.1)]

theorem coord_compl (hs : Scale K w u) (hi : i ≤ K.w) :
    coord K w u (K.w-i) = w - coord K w u i := by
  by_cases h : K = .D5
  · subst K
    change i ≤ 5 at hi
    have e : (5-i+2)/5 + (i+2)/5 = 1 := by omega
    have e' : (((5-i+2)/5:ℕ):ℝ) + (((i+2)/5:ℕ):ℝ) = 1 := by exact_mod_cast e
    simp only [coord,Kind.w,Nat.cast_sub hi,Nat.cast_ofNat]
    linear_combination (w-5*u) * e'
  · rw [hs.regular h,hs.regular h,Nat.cast_sub hi,sub_mul,
      hs.width.resolve_right (fun he => h he.1)]

theorem coord_add (hs : Scale K w u) (hi : Near K.w i) (hj : Near K.w j) :
    coord K w u (i+j) = coord K w u i + coord K w u j := by
  by_cases h : K = .D5
  · subst K
    simp only [Near,Kind.w] at hi hj
    have e : (i+j+2)/5 = (i+2)/5 + (j+2)/5 := by omega
    simp only [coord,e,Nat.cast_add]
    ring
  · rw [hs.regular h,hs.regular h,hs.regular h,Nat.cast_add,add_mul]

theorem coord_sub (hs : Scale K w u) (hi : Near K.w i) (hj : Near K.w j) (hle : j ≤ i) :
    coord K w u (i-j) = coord K w u i - coord K w u j := by
  by_cases h : K = .D5
  · subst K
    simp only [Near,Kind.w] at hi hj
    have e : (i-j+2)/5 + (j+2)/5 = (i+2)/5 := by omega
    have e' : (((i-j+2)/5:ℕ):ℝ) + (((j+2)/5:ℕ):ℝ) = (((i+2)/5:ℕ):ℝ) := by
      exact_mod_cast e
    simp only [coord,Nat.cast_sub hle]
    linear_combination (w-Kind.D5.w*u)*e'
  · rw [hs.regular h,hs.regular h,hs.regular h,Nat.cast_sub hle,sub_mul]

end Poly.Lift.Restrict.Window
