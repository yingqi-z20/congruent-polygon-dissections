module

public import Rounding.AverageRegroup

/-! Quantitative smallness of the lifted, twice-averaged flow in §5.
The bound is uniform in the window, the graph, and the choice of lifts. -/

@[expose] public section
noncomputable section
namespace Rounding.Graph
open scoped Classical
open Rounding.Average
variable {V E : Type} {d : ℕ} (G : Graph V E)

def avgConst (B d : ℕ) (M : ℝ) : ℝ :=
  (vol d (B^2) : ℝ) * d * B * max 1 (pathError B d M)

theorem avgConst_nonneg (B d : ℕ) {M : ℝ} (hm : 0 ≤ M) : 0 ≤ avgConst B d M := by
  unfold avgConst
  exact mul_nonneg (by positivity) ((pathError_nonneg B d hm).trans (le_max_right _ _))

private theorem sum_lifts_le (X : Finset (Grid d)) (A : Grid d → Fin d → ℝ)
    (T : Grid d → Fin d → ℝ) {W L : ℝ} (hL : 0 ≤ L)
    (hA : ∀ x ∈ X, ∀ j, |A x j| ≤ L)
    (hT : ∀ x ∈ X, ∀ j, |T x j| ≤ W) :
    |∑ x ∈ X, ∑ j, A x j * T x j| ≤ (X.card : ℝ) * (d * (L*W)) := by
  apply abs_sum_bound
  intro x hx
  have h (j : Fin d) (_ : j ∈ (Finset.univ : Finset (Fin d))) :
      |A x j * T x j| ≤ L * W := by
    rw [abs_mul]
    exact mul_le_mul (hA x hx j) (hT x hx j) (abs_nonneg _) hL
  simpa only [Finset.card_univ, Fintype.card_fin] using abs_sum_bound _ h

private theorem avg_support {B N r : ℕ} {y u v w t : Grid d}
    (hy : y ∈ box 0 N) (hu : u ∈ box 0 B) (hv : v ∈ box 0 r) (hw : w ∈ box 0 r)
    (ht : y + u + -(v+w) ∈ box 0 (N+2*r+B) →
      t ∈ box (y + u + -(v+w)) (B^2)) :
    y + u + -(v+w) ∈ box 0 (N+2*r+B) ∩ box t (B^2) := by
  have h : y + u + -(v+w) ∈ box 0 (N+2*r+B) := by
    refine mem_box.mpr ?_
    intro i
    have h₁ := mem_box.mp hy i
    have h₂ := mem_box.mp hu i
    have h₃ := mem_box.mp hv i
    have h₄ := mem_box.mp hw i
    simp only [Pi.zero_apply, sub_zero, Pi.add_apply, Pi.neg_apply, abs_le] at *
    omega
  exact Finset.mem_inter.mpr ⟨h,mem_box.mpr (fun i => by
    rw [abs_sub_comm]
    exact mem_box.mp (ht h) i)⟩

/-- A uniform bound on each edge of the extended window. The coefficient
only depends on the graph bounds and the dimension. -/
theorem smooth_le (s S : Finset E) (π : V → Grid d) (B N r : ℕ)
    (U : E → Grid d → Fin d → ℝ) (T : Grid d → Fin d → E → ℝ)
    (z : E → ℝ) {M η : ℝ} (hd : 2 ≤ d) (hB : 1 ≤ B) (hr : B ≤ r)
    (hm : 0 ≤ M) (hη : 0 ≤ η)
    (hz : ∀ e ∈ s, |z e| ≤ M)
    (hsrc : ∀ e ∈ s, π (G.src e) ∈ box (0 : Grid d) N)
    (hf : ∀ x : Grid d, (s.filter (fun e => π (G.src e) = x)).card ≤ B^2)
    (hU : ∀ e ∈ s, ∀ u ∈ box (0 : Grid d) B, ∀ j, |U e u j| ≤ (B : ℝ)*d)
    (hdU : ∀ e ∈ s, ∀ j, ∑ u ∈ box (0 : Grid d) B, U e u j =
      (π (G.dst e) j : ℝ) - (π (G.src e) j : ℝ))
    (hT : ∀ x ∈ box (0 : Grid d) (N+2*r+B), ∀ j, ∀ a ∈ S,
      |T x j a| ≤ (B : ℝ) ∧ (T x j a ≠ 0 → π (G.src a) ∈ box x (B^2)))
    (hsmall : ∀ (x : Grid d) (j : Fin d),
      |∑ v ∈ box (0 : Grid d) r, G.moment s π r z (x+v) j| ≤ η * (vol d r : ℝ)^2) :
    ∀ a ∈ S, |smooth s r z (G.lifted π B U T) a| ≤ avgConst B d M * (η + 1/(r : ℝ)) := by
  intro a ha
  let X := box (0 : Grid d) (N+2*r+B) ∩ box (π (G.src a)) (B^2)
  have hX : (X.card : ℝ) ≤ vol d (B^2) := by
    have h : X ⊆ box (π (G.src a)) (B^2) := fun _ hx => (Finset.mem_inter.mp hx).2
    exact Nat.cast_le.mpr ((Finset.card_le_card h).trans_eq (card_box _ _))
  have hXT (x : Grid d) (hx : x ∈ X) (j : Fin d) : |T x j a| ≤ (B : ℝ) :=
    (hT x (Finset.mem_inter.mp hx).1 j a ha).1
  have hr' : 0 < r := lt_of_lt_of_le hB hr
  have hd' : 0 < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hV : 0 < (vol d r : ℝ)^2 := by unfold vol; positivity
  have hP := pathError_nonneg B d hm
  have hK : η + pathError B d M * (1 / (r : ℝ)) ≤
      max 1 (pathError B d M) * (η + 1 / (r : ℝ)) := by
    rw [mul_add]
    exact add_le_add (le_mul_of_one_le_left hη (le_max_left _ _))
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
  rw [G.smooth_eq_moments s π B r U T z a X (fun e he u hu v hv w hw j h =>
    avg_support (hsrc e he) hu hv hw (fun hx => (hT _ hx j a ha).2 h)),
    abs_div, abs_of_pos hV, div_le_iff₀ hV]
  refine (sum_lifts_le X _ (fun x j => T x j a)
    (show 0 ≤ (η + pathError B d M * (1/(r : ℝ))) * (vol d r : ℝ)^2 by positivity)
    (fun x _ j => G.sum_pathMoment s π B r U z hr' hm hz hf hU hdU hsmall x j) hXT).trans ?_
  have hc := mul_le_mul
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hX hd'.le)
      (Nat.cast_nonneg (α := ℝ) B)) hK (by positivity) (by positivity)
  unfold avgConst
  calc
    _ = (X.card : ℝ) * d * B * (η + pathError B d M * (1/(r : ℝ))) *
          (vol d r : ℝ)^2 := by ring
    _ ≤ _ := by
      rw [mul_assoc ((vol d (B^2) : ℝ) * d * B)]
      exact mul_le_mul_of_nonneg_right hc hV.le

end Rounding.Graph
