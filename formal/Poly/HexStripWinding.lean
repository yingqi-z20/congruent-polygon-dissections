module

public import Poly.HexStripSubdivide
public import Poly.WindingTile
public import Poly.WindingTileFrame
public import Poly.WindingBalance

@[expose] public section

/-! A boundary cancellation criterion for tilings by positive parallelograms.
It uses the triangle winding theorem on the two sides of each diagonal. -/

noncomputable section
namespace Poly.HexStrip
open Hepta Set Complex
namespace Rotating

variable {p u v : ℂ} {n : ℕ}

theorem det_div (u v : ℂ) : height u v = Winding.det u v / normSq u := by
  change (v/u).im = _
  rw [div_im,Winding.det,sub_div,mul_comm v.im,mul_comm v.re]

theorem det_pos (hu : u ≠ 0) (hv : 0 < height u v) : 0 < Winding.det u v := by
  rw [det_div] at hv
  simpa only [zero_mul] using (lt_div_iff₀ (normSq_pos.mpr hu)).mp hv

private theorem in_triangle (p u v : ℂ) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hxy : x+y ≤ 1) :
    p + x • u + y • v ∈ Winding.tri p (p+u) (p+v) := by
  let a : Fin 3 → ℝ := ![1-x-y,x,y]
  let z : Fin 3 → ℂ := ![p,p+u,p+v]
  have h₀ : ∀ i ∈ Finset.univ, 0 ≤ a i := by
    intro i _
    fin_cases i <;> simp [a] <;> linarith
  have h₁ : ∑ i, a i = 1 := by simp [a,Fin.sum_univ_three]; ring
  have hz : ∀ i ∈ Finset.univ, z i ∈ Winding.tri p (p+u) (p+v) := by
    intro i _
    apply subset_convexHull
    fin_cases i <;> simp [z]
  have h := (convex_convexHull ℝ _).sum_mem h₀ h₁ hz
  rw [Fin.sum_univ_three] at h
  have e : p + x • u + y • v = a 0 • z 0 + a 1 • z 1 + a 2 • z 2 := by
    simp [z,a]
    ring
  rw [e]
  exact h

private theorem triangle_union (p : ℂ) (hu : u ≠ 0) (hv : 0 < height u v) :
    Winding.tri p (p+u) (p+v) ∪ Winding.tri (p+u+v) (p+v) (p+u) = para p u v := by
  have h := (para_cell p hu hv.ne').body.convex
  obtain ⟨h₀,h₁,h₂,h₃⟩ := para_vertices p u v
  apply Subset.antisymm
  · apply union_subset
    · apply convexHull_min _ h
      simp only [insert_subset_iff,singleton_subset_iff]
      exact ⟨h₀,h₁,h₂⟩
    · apply convexHull_min _ h
      simp only [insert_subset_iff,singleton_subset_iff]
      exact ⟨h₃,h₂,h₁⟩
  · rintro _ ⟨x,hx,y,hy,rfl⟩
    rcases le_total (x+y) 1 with hxy|hxy
    · exact Or.inl (in_triangle _ _ _ hx.1 hy.1 hxy)
    right
    have he := in_triangle (p+u+v) (-u) (-v) (sub_nonneg.mpr hx.2) (sub_nonneg.mpr hy.2)
      (by linarith)
    rw [show p+u+v + -u = p+v by abel,show p+u+v + -v = p+u by abel] at he
    have e : p + x • u + y • v = p+u+v + (1-x) • (-u) + (1-y) • (-v) := by
      simp only [real_smul,ofReal_sub,ofReal_one]
      ring
    rw [e]
    exact he

def boundary (z p u v : ℂ) : ℤ :=
  Winding.edge z p (p+u) + Winding.edge z (p+u) (p+u+v) +
  Winding.edge z (p+u+v) (p+v) + Winding.edge z (p+v) p

/-- A family of positively oriented parallelograms tiles the regular
polygon if the sum of their directed boundary chains agrees with its boundary. -/
theorem tiling {ι : Type*} [Fintype ι] (hn : 3 ≤ n) (p u v : ι → ℂ)
    (hu : ∀ t, u t ≠ 0) (hv : ∀ t, 0 < height (u t) (v t))
    (he : ∀ z, ∑ t, boundary z (p t) (u t) (v t) =
      ∑ i : Fin n, Winding.edge z (root n ^ i.val) (root n ^ (i.val+1))) :
    Tiling (frame n 1) (fun t => para (p t) (u t) (v t)) := by
  let A (t : ι) (b : Bool) := bif b then p t else p t + u t + v t
  let B (t : ι) (b : Bool) := bif b then p t + u t else p t + v t
  let C (t : ι) (b : Bool) := bif b then p t + v t else p t + u t
  have hp (t : ι) (b : Bool) : 0 < Winding.det (B t b - A t b) (C t b - A t b) := by
    cases b
    · simp only [A,B,C,Bool.cond_false,show p t + v t - (p t + u t + v t) = -u t by abel,
        show p t + u t - (p t + u t + v t) = -v t by abel]
      simpa only [Winding.det,neg_re,neg_im,neg_mul_neg] using det_pos (hu t) (hv t)
    · simpa only [A,B,C,Bool.cond_true,add_sub_cancel_left] using det_pos (hu t) (hv t)
  have hsum (z : ℂ) (t : ι) :
      ∑ b : Bool, (Winding.edge z (A t b) (B t b) + Winding.edge z (B t b) (C t b)
        + Winding.edge z (C t b) (A t b)) = boundary z (p t) (u t) (v t) := by
    simp only [Fintype.sum_bool,A,B,C,Bool.cond_true,Bool.cond_false,boundary]
    rw [Winding.edge_rev z (p t + u t) (p t + v t)]
    ring
  have h := Winding.tiling A B C (fun _ : Fin n => 0) (fun i => 1*root n^i.val)
    (fun i => 1*root n^(i.val+1)) hp (Winding.fan_pos_zero hn one_ne_zero)
    (Winding.frame_fan hn one_ne_zero) (fun z => by
      rw [Winding.fan_boundary hn]
      simp only [one_mul,hsum,he])
  have e (t : ι) : (⋃ b : Bool, Winding.tri (A t b) (B t b) (C t b)) =
      para (p t) (u t) (v t) := by
    rw [← triangle_union _ (hu t) (hv t)]
    ext z
    simp only [mem_iUnion,Bool.exists_bool,A,B,C,Bool.cond_false,Bool.cond_true,
      mem_union,or_comm]
  simp_rw [e] at h
  exact h

end Rotating
end Poly.HexStrip
