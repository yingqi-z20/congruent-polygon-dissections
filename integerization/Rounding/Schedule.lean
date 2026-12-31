module

public import Rounding.ScheduleBatch

@[expose] public section

/-! A single scale suffices for every colour batch of the integerization
argument. The powers are fixed before taking the common base n large.
In particular the next congestion bound of each batch is literally
the input bound of its successor. -/

noncomputable section
namespace Rounding
open Filter

namespace Growth

def exponent (d J : ℕ) : ℕ := 100*(d+10)^(J+1)
def gap (d J i : ℕ) : ℕ := (d+10)^(J-i)
def radiusExp (d J i : ℕ) : ℕ := exponent d J - gap d J i
def massExp (d J i : ℕ) : ℕ := exponent d J - (d+10)*gap d J i + 1
def segmentExp (d J i : ℕ) : ℕ := exponent d J + 2*(d*gap d J i) + 4

def sizeAt (d J n i : ℕ) : Size :=
  ⟨n^(massExp d J i + 3),n^(radiusExp d J i)⟩

def massAt (d J n i : ℕ) : ℝ := (n:ℝ)^(massExp d J i)

theorem degrees_at (d J i : ℕ) (hd : 2 ≤ d) :
    Degrees d (exponent d J) (radiusExp d J i) (massExp d J i) (segmentExp d J i) := by
  have hg : 1 ≤ gap d J i := Nat.pow_pos (by omega)
  apply degrees hd hg
  rw [exponent,gap,pow_succ',Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_right (by omega) (Nat.sub_le J i)))

theorem mass_next {d J i : ℕ} (hi : i < J) :
    massExp d J (i+1) = radiusExp d J i + 1 := by
  have h : gap d J i = (d+10)*gap d J (i+1) := by
    rw [gap,gap,show J-i = J-(i+1)+1 by omega,pow_succ']
  rw [massExp,radiusExp,h]

theorem feasible_at (d B R J i : ℕ) (ε : ℝ)
    (hd : 2 ≤ d) (hB : 1 ≤ B) (hε : 0 < ε) (hi : i < J) :
    ∀ᶠ n : ℕ in atTop, FeasibleSize d B (n^exponent d J) R (sizeAt d J n i)
      (massAt d J n i) (massAt d J n (i+1)) ε := by
  filter_upwards [feasible (degrees_at d J i hd) B R ε hB hε] with n hn
  unfold massAt
  rw [mass_next hi]
  exact hn

end Growth

open Growth

/-- A single lower threshold on n works for all i < J. -/
theorem schedule_eventually (d B R J : ℕ) (M ε : ℝ)
    (hd : 2 ≤ d) (hB : 1 ≤ B) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, B ≤ n^exponent d J ∧ M ≤ massAt d J n 0 ∧
      ∀ i < J, FeasibleSize d B (n^exponent d J) R (sizeAt d J n i)
        (massAt d J n i) (massAt d J n (i+1)) ε := by
  have hg := degrees_at d J 0 hd
  have hm := hg.mpos
  have hm' := (Bound.const M).lt_pow (massExp d J 0) (by omega)
  have hall : ∀ᶠ n : ℕ in atTop, ∀ i ∈ Finset.range J,
      FeasibleSize d B (n^exponent d J) R (sizeAt d J n i)
        (massAt d J n i) (massAt d J n (i+1)) ε := by
    rw [eventually_all_finset]
    exact fun i hi => feasible_at d B R J i ε hd hB hε (Finset.mem_range.mp hi)
  filter_upwards [hall,hm',eventually_ge_atTop B] with n ha h₁ h₂
  exact ⟨h₂.trans (Nat.le_self_pow (Nat.ne_of_gt hg.kpos) n),h₁.le,
    fun i hi => ha i (Finset.mem_range.mpr hi)⟩

/-- One integer scale and a compatible sequence of windows, averaging
radii and congestion bounds for the prescribed number of batches. -/
theorem schedule (d B R J : ℕ) (M ε : ℝ)
    (hd : 2 ≤ d) (hB : 1 ≤ B) (hε : 0 < ε) :
    ∃ L : ℕ, ∃ p : ℕ → Size, ∃ m : ℕ → ℝ, B ≤ L ∧ M ≤ m 0 ∧
      ∀ i < J, FeasibleSize d B L R (p i) (m i) (m (i+1)) ε := by
  obtain ⟨n,hn⟩ := (schedule_eventually d B R J M ε hd hB hε).exists
  exact ⟨n^exponent d J,sizeAt d J n,massAt d J n,hn⟩

end Rounding
