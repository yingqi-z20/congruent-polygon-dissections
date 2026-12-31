module

public import Rounding.Circuit
public import Rounding.Window

@[expose] public section

/-! A weighted family of replacement paths and the finite cancellation
identity used for their vertex connectors. -/

noncomputable section
namespace Rounding.Graph
open scoped Classical

variable {V E : Type} {d B k : ℕ} {G : Graph V E} {M : ℝ} {z : E → ℝ}

def moved (z : E → ℝ) (T : E → List (E × Bool)) (a : E) : ℝ :=
  ∑' e, z e * net (T e) a

def exchangeCharge (B d k : ℕ) (M : ℝ) : ℝ :=
  ((vol d (B*(1+k+k+k)) * B^2 : ℕ) : ℝ) * (M * ((1+k+k+k : ℕ) : ℝ))

theorem exchangeCharge_nonneg (B d k : ℕ) (hm : 0 ≤ M) : 0 ≤ exchangeCharge B d k M := by
  unfold exchangeCharge
  positivity

namespace Exchange

/-- Every edge with source at metric distance at most k lies in a specific
finite window, in a chart centred at the testing vertex. -/
theorem include_source (A : Atlas G d B) {c : V} {e : E} (h : A.ρ c (G.src e) ≤ k) :
    e ∈ A.edges c (B*k) := by
  have hup := A.geom.upper c c (G.src e)
  rw [A.geom.origin] at hup
  exact (A.mem_edges ..).mpr
    (mem_box.mpr fun j => (mem_box.mp hup j).trans (Nat.cast_le.mpr (Nat.mul_le_mul_left B h)))

private theorem probe (U : Finset V) (p : V → ℝ) (hu : ∀ v, p v ≠ 0 → v ∈ U) (x : V) :
    ∑ v ∈ U, (if x = v then (1:ℝ) else 0) * p v = p x := by
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq]
  by_cases hx : x ∈ U
  · exact ite_eq_left hx
  · rw [ite_eq_right hx]
    exact (not_ne_iff.mp fun h => hx (hu x h)).symm

/-- A finitely supported potential can be tested on any finite edge set
containing the stars of its support. No assumption of global summability of
the given circulation is needed. -/
theorem cancel {A : Atlas G d B} (hz : A.Conserved z)
    (U : Finset V) (s : Finset E) (p : V → ℝ)
    (hu : ∀ v, p v ≠ 0 → v ∈ U) (hs : ∀ v ∈ U, A.star v ⊆ s) :
    ∑ e ∈ s, z e * (p (G.src e) - p (G.dst e)) = 0 := by
  let δ (e : E) (v : V) :=
    (if G.src e = v then (1:ℝ) else 0) - (if G.dst e = v then 1 else 0)
  calc
    _ = ∑ e ∈ s, ∑ v ∈ U, z e * δ e v * p v := by
      refine Finset.sum_congr rfl fun e _ => ?_
      simp only [mul_assoc, ← Finset.mul_sum, δ, sub_mul, Finset.sum_sub_distrib, probe U p hu]
    _ = ∑ v ∈ U, (∑ e ∈ s, z e * δ e v) * p v := by
      rw [Finset.sum_comm]
      simp only [Finset.sum_mul]
    _ = 0 := by
      refine Finset.sum_eq_zero fun v hv => ?_
      rw [← Finset.sum_subset (hs v hv)]
      · exact mul_eq_zero_of_left (hz v) _
      · intro e _ he
        have hne := mt (A.mem_star v e).mpr he
        simp [δ, (not_or.mp hne).1, (not_or.mp hne).2]

end Exchange
end Rounding.Graph
