module

public import Poly.HexPlanePose
public import Poly.HexStrip
public import Poly.Scaling

@[expose] public section

/-! Regroup the six closed triangles of each lattice placement, then
cut every placed copy by transporting the same translates of the narrow band. -/

noncomputable section
namespace Poly.HexPlane
open Set HexGrid HexStrip Hepta

/-- The two parallelograms of the folded strip are precisely the six cells
listed in the integer certificate, including their common boundaries. -/
theorem prototype_eq : P E = ⋃ j, triangle (prot j) := by
  ext z
  obtain ⟨⟨x,y⟩,rfl⟩ := E.surjective z
  rw [P, E.injective.mem_set_image, mem_ofPred_eq, mem_iUnion]
  dsimp only
  constructor
  · rintro ⟨hy,hy',hx,hx'⟩
    rcases le_total y 0 with h | h
    · rw [min_eq_left h] at hx hx'
      rcases le_total x 1 with h₁ | h₁
      · refine ⟨2, ?_⟩
        norm_num [triangle, prot, slab]
        exact ⟨⟨by linarith, h₁⟩, ⟨hy,h⟩, by linarith, by linarith⟩
      · refine ⟨5, ?_⟩
        norm_num [triangle, prot, slab]
        exact ⟨⟨h₁, by linarith⟩, ⟨hy,h⟩, by linarith, by linarith⟩
    · rw [min_eq_right h, add_zero] at hx hx'
      rcases le_total y 1 with h₁ | h₁
      · rcases le_total (x+y) 1 with h₂ | h₂
        · refine ⟨0, ?_⟩
          norm_num [triangle, prot, slab]
          exact ⟨⟨hx,hx'⟩, ⟨h,h₁⟩, by linarith, by linarith⟩
        · refine ⟨3, ?_⟩
          norm_num [triangle, prot, slab]
          exact ⟨⟨hx,hx'⟩, ⟨h,h₁⟩, by linarith, by linarith⟩
      · rcases le_total (x+y) 2 with h₂ | h₂
        · refine ⟨1, ?_⟩
          norm_num [triangle, prot, slab]
          exact ⟨⟨hx,hx'⟩, ⟨h₁,hy'⟩, by linarith, by linarith⟩
        · refine ⟨4, ?_⟩
          norm_num [triangle, prot, slab]
          exact ⟨⟨hx,hx'⟩, ⟨h₁,hy'⟩, by linarith, by linarith⟩
  · rintro ⟨j,hj⟩
    fin_cases j <;> norm_num [triangle, prot, slab] at hj <;>
      rcases le_total y 0 with h | h
    all_goals
      first | rw [min_eq_left h] | rw [min_eq_right h]
      exact ⟨by linarith, by linarith, by linarith, by linarith⟩

theorem H_frame {s : ℕ} (hs : 0 < s) : H s = frame 6 s := by
  rw [← H_scale (by exact_mod_cast hs : 0 < (s : ℝ)), H_one, Complex.ofReal_natCast]
  exact scale_frame _ (by exact_mod_cast hs.ne')

/-- This transfer applies to any six-cell prototype and any certified
one-to-one labelling of all cells of the large hexagon. -/
theorem transport {s : ℕ} (hs : 0 < s) {A : Set ℂ} {tile : Fin 6 → Site}
    (ht : ∀ j, valid (tile j)) (he : A = ⋃ j, triangle (tile j))
    (f : Fin (s^2) → Pose) (e : Fin (s^2) × Fin 6 ≃ {p : Site // board s p})
    (ha : ∀ i j, (e (i,j)).val = act (f i) (tile j)) :
    Tiling (frame 6 s) (fun i => motion (f i) '' A) := by
  have hg := (triangular_tiling s hs).reindex e
  have eq (i : Fin (s^2)) : motion (f i) '' A = ⋃ j, triangle (e (i,j)).val := by
    rw [he, image_iUnion]
    apply iUnion_congr
    intro j
    rw [ha, motion_triangle _ (ht j)]
  simp_rw [eq]
  rw [← H_frame hs]
  exact Tiling.group (B := fun i j => triangle (e (i,j)).val) hg
    (fun _ _ => triangle_closed _)

/-- Split each copy by the same cuts in its own frame. -/
theorem refine_copies {s t : ℕ} (ht : 1 ≤ t) (f : Fin (s^2) → Pose)
    (h : Tiling (frame 6 s) (fun i => motion (f i) '' P E)) :
    Tiling (frame 6 s) (fun ij : Fin (s^2) × Fin t =>
      ((slide E t ij.2).trans (motion (f ij.1))) '' band E 0 (1 / t)) := by
  have hg := Tiling.bind
    (B := fun i j => motion (f i) '' (slide E t j '' band E 0 (1/t))) h
    (fun i => (subdivide_band E t ht).image (motion (f i)))
  simp only [image_image] at hg
  exact hg

end Poly.HexPlane
