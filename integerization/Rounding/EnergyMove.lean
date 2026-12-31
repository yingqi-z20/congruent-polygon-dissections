module

public import Rounding.EnergyBasic
public import Rounding.EnergyPath

/-! The direction of a residual edge gives an allowed integral move.
An edge-simple directed closed walk therefore gives a legal competitor
for the finite minimization problem. -/

@[expose] public section

noncomputable section
namespace Rounding.Graph
open scoped Classical

variable {V E : Type} {G : Graph V E}

variable {s : Finset E} {h f lo hi F g₀ : E → ℝ} {x y : V} {p : List E}

def direction (h : E → ℝ) (e : E) : ℝ := if h e < 0 then -1 else 1

@[simp] theorem abs_direction (h : E → ℝ) (e : E) : |direction h e| = 1 := by
  unfold direction
  split <;> simp

theorem direction_delta (G : Graph V E) (h : E → ℝ) (e : E) (φ : V → ℝ) :
    direction h e * (φ (G.dst e) - φ (G.src e)) =
      φ ((G.orient h).dst e) - φ ((G.orient h).src e) := by
  by_cases he : h e < 0 <;> simp [direction, orient, he]

theorem sub_balanced {a b : E → ℝ} (ha : G.Bal s a) (hb : G.Bal s b) :
    G.Bal s (a-b) := by
  intro φ
  simp only [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib, ha φ, hb φ, sub_self]

def move (h : E → ℝ) (p : List E) (e : E) := if e ∈ p then direction h e else 0

theorem move_sum (hp : G.Walk (s.filter fun e => h e ≠ 0) x y p)
    (hd : p.Nodup) (u : E → ℝ) :
    ∑ e ∈ s, move h p e * u e = toll (fun e => direction h e * u e) p := by
  have hsub : p.toFinset ⊆ s := by
    intro e he
    exact (Finset.mem_filter.mp (hp.mem (List.mem_toFinset.mp he))).1
  rw [← Finset.sum_subset hsub (f := fun e => move h p e * u e)
    (fun e _ he => by simp [move, List.mem_toFinset.not.mp he])]
  rw [List.sum_toFinset _ hd, toll]
  apply congrArg List.sum
  apply List.map_congr_left
  intro e he
  simp [move, he]

theorem Walk.telescope (hp : G.Walk s x y p) (φ : V → ℝ) :
    toll (fun e => φ (G.dst e) - φ (G.src e)) p = φ y - φ x := by
  induction hp with
  | nil => simp
  | cons he _ ih =>
    rw [toll_cons, ih]
    ring

theorem move_balanced (hp : (G.orient h).Walk (s.filter fun e => h e ≠ 0) x x p)
    (hd : p.Nodup) : G.Bal s (move h p) := by
  intro φ
  rw [move_sum hp hd (fun e => φ (G.dst e) - φ (G.src e))]
  simp only [direction_delta, hp.telescope φ, sub_self]


private theorem room {a b : ℝ} (ha : ∃ i : ℤ, a = i) (hb : ∃ j : ℤ, b = j)
    (hab : a < b) : a + 1 ≤ b := by
  obtain ⟨i,rfl⟩ := ha
  obtain ⟨j,rfl⟩ := hb
  have hij : i < j := Int.cast_lt.mp hab
  exact_mod_cast (show i + 1 ≤ j by omega)

theorem move_legal (hl : IsIntOn s lo) (hh : IsIntOn s hi)
    (hF : G.Legal s f lo hi F)
    (hg : ∀ e ∈ s, lo e ≤ g₀ e ∧ g₀ e ≤ hi e)
    (hp : (G.orient (F-g₀)).Walk (s.filter fun e => (F-g₀) e ≠ 0) x x p)
    (hd : p.Nodup) :
    G.Legal s f lo hi (F - move (F-g₀) p) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro e he
    obtain ⟨n,hn⟩ := hF.1 e he
    rw [Pi.sub_apply, hn, move]
    split
    · unfold direction
      split
      · exact ⟨n - (-1), by push_cast; rfl⟩
      · exact ⟨n - 1, by push_cast; rfl⟩
    · exact ⟨n, sub_zero _⟩
  · rw [sub_right_comm]
    exact sub_balanced hF.2.1 (move_balanced hp hd)
  · intro e he
    obtain ⟨hlF,hhF⟩ := hF.2.2.1 e he
    obtain ⟨hlg,hhg⟩ := hg e he
    rw [Pi.sub_apply, move]
    split
    · rename_i hmem
      have hne := (Finset.mem_filter.mp (hp.mem hmem)).2
      unfold direction
      rw [Pi.sub_apply] at hne ⊢
      split
      · rename_i lt
        have ht := room (hF.1 e he) (hh e he) (by linarith)
        constructor <;> linarith
      · rename_i ge
        have ht := room (hl e he) (hF.1 e he) (by
          have hpos : 0 < F e - g₀ e := lt_of_le_of_ne (le_of_not_gt ge) (Ne.symm hne)
          linarith)
        constructor <;> linarith
    · simpa using And.intro hlF hhF
  · intro e he
    have hmem : e ∉ p := fun h => he (Finset.mem_filter.mp (hp.mem h)).1
    simp [move, hmem, hF.2.2.2 e he]

end Rounding.Graph
