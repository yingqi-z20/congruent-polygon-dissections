module

public import Poly.OctBoundaryDefect

@[expose] public section

/-! Noncommutative boundary identity for the odd-width octagon branch
of `hexagon/octagon-word.zh.md`. All words below are composed in order
along the positive boundary orientation. -/

noncomputable section
namespace Poly.HexStrip.Rows
open Hepta

namespace Oct
variable {k m : ℕ} {R : Rows 4 k m} {D : R.PerpData} {G : Type} [Group G]
  {g : Dir → G} {F : ℂ → G} {W : Dir → ℂ → C G}

theorem compose_four (f : ℕ → G) (a : Dir → G) (u : Dir → C G)
    (h : ∀ i : Dir, f i.val * a i = out (u i) * f (i.val+1)) :
    f 0 * (a 0 * a 1 * a 2 * a 3) = out (∑ i, u i) * f 4 := by
  rw [Fin.sum_univ_four]
  have h0 : f 0 * a 0 = out (u 0) * f 1 := h 0
  have h1 : f 1 * a 1 = out (u 1) * f 2 := h 1
  have h2 : f 2 * a 2 = out (u 2) * f 3 := h 2
  have h3 : f 3 * a 3 = out (u 3) * f 4 := h 3
  exact compose (compose (compose h0 h1) h2) h3

theorem close_loop {a b c d x : G}
    (h : x * (a*b*c*d * (a⁻¹*b⁻¹*c⁻¹*d⁻¹)) = x) : a*b*c*d = d*c*b*a := by
  rw [← mul_inv_eq_one]
  apply mul_left_cancel (a := x)
  rw [mul_one]
  simp only [mul_inv_rev,mul_assoc] at h ⊢
  exact h

theorem read_boundary (E : Edges R (Defect D g F W))
    (hz : (∑ i, (frontInc W i + backInc W i)) = 0) : squareWord g D.M := by
  have hf (i : Dir) : F (root 8 ^ i.val) * g i ^ D.M =
      out (frontInc W i) * F (root 8 ^ (i.val+1)) := by
    have h := E.front i
    rw [Defect,step_vertex] at h
    exact h
  have hb (i : Dir) : F (-(root 8 ^ i.val)) * (g i ^ D.M)⁻¹ =
      out (backInc W i) * F (-(root 8 ^ (i.val+1))) := by
    have h := E.back i
    rw [Defect,step_opposite] at h
    exact h
  have h₁ := compose_four (fun n => F (root 8 ^ n)) (fun i => g i ^ D.M) (frontInc W) hf
  have h₂ := compose_four (fun n => F (-(root 8 ^ n))) (fun i => (g i ^ D.M)⁻¹) (backInc W) hb
  have h4 : root 8 ^ 4 = -1 := by
    simpa only [show 2 * (4:ℕ) = 8 by decide] using half_turn R.hn
  rw [pow_zero,h4] at h₁ h₂
  rw [neg_neg] at h₂
  have h := compose h₁ h₂
  rw [Finset.sum_add_distrib] at hz
  rw [hz,out_zero,one_mul] at h
  exact close_loop h

end Oct

theorem OddData.outer_word {k m : ℕ} {R : Rows 4 k m} {D : R.PerpData} (O : OddData D)
    {G : Type} [Group G] (g z : Dir → G) (h : Relations g z O.word) :
    squareWord g D.M := by
  obtain ⟨F,W,E⟩ := Oct.defect_exists O g z h
  exact Oct.read_boundary E (Oct.total_zero O g z h E)

end Poly.HexStrip.Rows
