module

public import Rounding.AverageShift
public import Rounding.Transit

/-! Stability of the displacement moment when the edge contribution is
spread along a bounded lattice path. -/

@[expose] public section
noncomputable section
namespace Rounding.Graph
open scoped Classical
open Rounding.Average
variable {V E : Type} {d : ℕ} (G : Graph V E)

/-- The coefficient of a lattice step after summing the source contributions
inside a translated cube. -/
def pathMoment (s : Finset E) (π : V → Grid d) (B r : ℕ) (z : E → ℝ)
    (U : E → Grid d → Fin d → ℝ) (x : Grid d) (j : Fin d) : ℝ :=
  ∑ u ∈ box (0 : Grid d) B, ∑ e ∈ s,
    if π (G.src e) + u ∈ box x r then z e * U e u j else 0

theorem moment_expand (s : Finset E) (π : V → Grid d) (B r : ℕ) (z : E → ℝ)
    (U : E → Grid d → Fin d → ℝ) (x : Grid d) (j : Fin d)
    (hdU : ∀ e ∈ s, ∀ j, ∑ u ∈ box (0 : Grid d) B, U e u j =
      (π (G.dst e) j : ℝ) - (π (G.src e) j : ℝ)) :
    G.moment s π r z x j = ∑ u ∈ box (0 : Grid d) B, ∑ e ∈ s,
      if π (G.src e) ∈ box x r then z e * U e u j else 0 := by
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e he
  rw [Finset.sum_ite_irrel, Finset.sum_const_zero, ← Finset.mul_sum, hdU e he j]

def pathError (B d : ℕ) (M : ℝ) : ℝ :=
  (vol d B : ℝ) * (((d * (4*B) + B) * (2*B+1)^d : ℕ) : ℝ) *
    ((B^2 : ℕ) : ℝ) * (M * ((B : ℝ)*d))

theorem pathError_nonneg (B d : ℕ) {M : ℝ} (hm : 0 ≤ M) : 0 ≤ pathError B d M := by
  unfold pathError
  positivity

theorem pathMoment_sub (s : Finset E) (π : V → Grid d) (B r : ℕ)
    (U : E → Grid d → Fin d → ℝ) (z : E → ℝ) {M : ℝ} (hr : 0 < r)
    (hm : 0 ≤ M) (hz : ∀ e ∈ s, |z e| ≤ M)
    (hf : ∀ x : Grid d, (s.filter (fun e => π (G.src e) = x)).card ≤ B^2)
    (hU : ∀ e ∈ s, ∀ u ∈ box (0 : Grid d) B, ∀ j, |U e u j| ≤ (B : ℝ)*d)
    (hdU : ∀ e ∈ s, ∀ j, ∑ u ∈ box (0 : Grid d) B, U e u j =
      (π (G.dst e) j : ℝ) - (π (G.src e) j : ℝ))
    (x : Grid d) (j : Fin d) :
    |G.pathMoment s π B r z U x j - G.moment s π r z x j| ≤
      pathError B d M * (vol d r : ℝ) / r := by
  rw [pathMoment, G.moment_expand s π B r z U x j hdU, ← Finset.sum_sub_distrib]
  have hL : 0 ≤ M * ((B : ℝ)*d) := by positivity
  have hu (u : Grid d) (h : u ∈ box 0 B) (e : E) (he : e ∈ s) :
      |z e * U e u j| ≤ M * ((B : ℝ)*d) := by
    rw [abs_mul]
    exact mul_le_mul (hz e he) (hU e he u h j) (abs_nonneg _) hm
  refine (abs_sum_bound _ (fun u h => cutoff_shift (p := fun e => π (G.src e)) hf hL
    (hu u h) x h r)).trans ?_
  have hcard : ((boxBand x r B).card : ℝ) * r ≤
      (((d * (4*B) + B) * (2*B+1)^d : ℕ) : ℝ) * vol d r := by
    exact_mod_cast boxBand_size x r B
  rw [card_box, ← show vol d B = (2*B+1)^d by rfl, le_div_iff₀ (by positivity : 0 < (r : ℝ))]
  refine le_trans ?_ (le_trans (mul_le_mul_of_nonneg_left hcard
    (show 0 ≤ (vol d B : ℝ) * ((B^2 : ℕ) : ℝ) * (M * ((B : ℝ)*d)) by positivity)) ?_)
  · exact le_of_eq (by ring)
  · unfold pathError
    exact le_of_eq (by ring)

theorem sum_pathMoment (s : Finset E) (π : V → Grid d) (B r : ℕ)
    (U : E → Grid d → Fin d → ℝ) (z : E → ℝ) {M η : ℝ} (hr : 0 < r)
    (hm : 0 ≤ M) (hz : ∀ e ∈ s, |z e| ≤ M)
    (hf : ∀ x : Grid d, (s.filter (fun e => π (G.src e) = x)).card ≤ B^2)
    (hU : ∀ e ∈ s, ∀ u ∈ box (0 : Grid d) B, ∀ j, |U e u j| ≤ (B : ℝ)*d)
    (hdU : ∀ e ∈ s, ∀ j, ∑ u ∈ box (0 : Grid d) B, U e u j =
      (π (G.dst e) j : ℝ) - (π (G.src e) j : ℝ))
    (hsmall : ∀ (x : Grid d) (j : Fin d),
      |∑ v ∈ box (0 : Grid d) r, G.moment s π r z (x+v) j| ≤ η * (vol d r : ℝ)^2)
    (x : Grid d) (j : Fin d) :
    |∑ v ∈ box (0 : Grid d) r, G.pathMoment s π B r z U (x+v) j| ≤
      (η + pathError B d M * (1 / (r : ℝ))) * (vol d r : ℝ)^2 := by
  have hw := abs_sum_bound (box (0 : Grid d) r)
    (fun v _ => G.pathMoment_sub s π B r U z hr hm hz hf hU hdU (x+v) j)
  rw [Finset.sum_sub_distrib, card_box, ← show vol d r = (2*r+1)^d by rfl] at hw
  have he := (abs_add_le _ _).trans (add_le_add hw (hsmall x j))
  rw [sub_add_cancel] at he
  exact he.trans (le_of_eq (by ring))

end Rounding.Graph
