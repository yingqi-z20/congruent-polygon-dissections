module

public import Rounding.CutBasic
public import Rounding.Walk
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

@[expose] public section

/-! Half of the absolute flux through a cut is directed outwards.
Combining this identity with a cut bound gives a lower bound on
the number of outgoing edges, even for signed circulations. -/

noncomputable section
namespace Rounding
open scoped Classical

def distanceBlock (K : ℝ) (B : ℕ) (M ε : ℝ) : ℕ := ⌈2*K*B*M/ε⌉₊ + 1

def distanceBound (K : ℝ) (B : ℕ) (M ε : ℝ) (t : ℕ) : ℕ :=
  distanceBlock K B M ε * t + distanceBlock K B M ε * t

namespace Graph
variable {V E : Type} (G : Graph V E)

def exits (s : Finset E) (h : E → ℝ) (U : Set V) : Finset E :=
  s.filter fun e => h e ≠ 0 ∧ (G.orient h).src e ∈ U ∧ (G.orient h).dst e ∉ U

private theorem cut_point (h : E → ℝ) (U : Set V) (e : E) :
    (if G.Cross U e then |h e| else 0) =
      2 * (if h e ≠ 0 ∧ (G.orient h).src e ∈ U ∧ (G.orient h).dst e ∉ U
        then |h e| else 0) + h e * ((if G.dst e ∈ U then 1 else 0) -
          (if G.src e ∈ U then 1 else 0)) := by
  rcases lt_trichotomy (h e) 0 with he | he | he
  · by_cases hs : G.src e ∈ U <;> by_cases hd : G.dst e ∈ U <;>
      simp [Cross,orient,he.ne,he,hs,hd,abs_of_neg he]
    ring
  · simp [he]
  · by_cases hs : G.src e ∈ U <;> by_cases hd : G.dst e ∈ U <;>
      simp [Cross,orient,he.ne',he.not_gt,hs,hd,abs_of_pos he]
    ring

theorem exits_balance (s : Finset E) (h : E → ℝ) (hbal : G.Bal s h) (U : Set V) :
    ∑ e ∈ s.filter (G.Cross U), |h e| = 2 * ∑ e ∈ G.exits s h U, |h e| := by
  rw [exits,Finset.sum_filter,Finset.sum_filter,Finset.mul_sum]
  conv_lhs =>
    arg 2
    ext e
    rw [cut_point]
  rw [Finset.sum_add_distrib,hbal (fun x => if x ∈ U then 1 else 0),add_zero]

theorem exits_lower {s a : Finset E} {h : E → ℝ} {M ε : ℝ}
    (hs : a ⊆ s) (hbal : G.Bal s h)
    (hup : ∀ e ∈ s, |h e| ≤ M) (hlo : ∀ e ∈ a, ε ≤ |h e|) (U : Set V) :
    ((a.filter (G.Cross U)).card : ℝ) * ε ≤ 2 * ((G.exits s h U).card : ℝ) * M := by
  have h₁ := (a.filter (G.Cross U)).card_nsmul_le_sum (fun e => |h e|) ε
    (fun e he => hlo e (Finset.mem_filter.mp he).1)
  have h₂ := (G.exits s h U).sum_le_card_nsmul (fun e => |h e|) M
    (fun e he => hup e (Finset.mem_filter.mp he).1)
  rw [nsmul_eq_mul] at h₁ h₂
  calc
    _ ≤ ∑ e ∈ a.filter (G.Cross U), |h e| := h₁
    _ ≤ ∑ e ∈ s.filter (G.Cross U), |h e| :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset_filter _ hs)
        (fun _ _ _ => abs_nonneg _)
    _ = 2 * ∑ e ∈ G.exits s h U, |h e| := G.exits_balance s h hbal U
    _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h₂ zero_le_two

end Graph

theorem distance_block_bound {m c l n B : ℕ} {K M ε : ℝ}
    (hK : 0 ≤ K) (hM : 0 ≤ M) (hε : 0 < ε)
    (hc : (m:ℝ) ≤ K * c) (hl : (c:ℝ) * ε ≤ 2 * (l:ℝ) * M) (hn : l ≤ n * B) :
    m ≤ distanceBlock K B M ε * n := by
  have hn' : (l:ℝ) ≤ (n:ℝ) * B := by exact_mod_cast hn
  have h₁ : (m:ℝ) ≤ 2*K*B*M/ε * n := by
    rw [div_mul_eq_mul_div,le_div_iff₀ hε]
    calc
      _ ≤ K * ((c:ℝ) * ε) := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hc hε.le
      _ ≤ K * (2 * l * M) := mul_le_mul_of_nonneg_left hl hK
      _ ≤ K * (2 * ((n:ℝ)*B) * M) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hn' zero_le_two) hM) hK
      _ = _ := by ring
  have h₂ : 2*K*B*M/ε ≤ (distanceBlock K B M ε:ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (Nat.le_succ _))
  exact_mod_cast h₁.trans (mul_le_mul_of_nonneg_right h₂ (Nat.cast_nonneg n))

end Rounding
