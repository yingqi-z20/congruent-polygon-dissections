module

public import Poly.RotationViews

@[expose] public section

/-! Parameterize an outer side from 0 to 1. Detect the aligned contacts
and distinguish the remaining contacts at a single vertex of a rotated
hull, without choosing any generic directions or cutting lines. -/

noncomputable section
namespace Poly.Rotation
open Set Hepta Complex

variable {n k : ℕ} {D : Dissection n k} {c a z : ℂ} {w : ℝ} {i : Fin k}

def line (n : ℕ) (a : ℂ) (x : ℝ) := a + x • dir n a

@[simp] theorem line_zero (n : ℕ) (a : ℂ) : line n a 0 = a := by simp [line]
@[simp] theorem line_one (n : ℕ) (a : ℂ) : line n a 1 = a*root n := by simp [line]

theorem line_injective (hn : 5 ≤ n) (ha : a ≠ 0) : Function.Injective (line n a) := by
  intro x y he
  exact smul_left_injective ℝ (dir_ne hn ha) (add_left_cancel he)

theorem line_coord (hn : 5 ≤ n) (ha : a ≠ 0) (x : ℝ) :
    ((line n a x-a)/dir n a).re = x := by
  rw [line,add_sub_cancel_left,real_smul,mul_div_cancel_right₀ _ (dir_ne hn ha),ofReal_re]

theorem line_mem (hn : 5 ≤ n) (ha : a ∈ crown n 1) (x : ℝ) :
    line n a x ∈ frame n 1 ↔ x ∈ Icc (0:ℝ) 1 := by
  have ha' := crown_ne ha (by omega) one_ne_zero
  have he : segment ℝ a (a+dir n a) = line n a '' Icc (0:ℝ) 1 := by
    rw [segment_eq_image',add_sub_cancel_left]
    rfl
  constructor
  · intro hx
    have hm := side_segment hn one_ne_zero ha hx (height_line _ _ _)
    rw [he] at hm
    exact (line_injective hn ha').mem_set_image.mp hm
  intro hx
  have ha₁ : a + dir n a ∈ frame n 1 := by
    rw [add_dir]
    exact subset_convexHull ℝ _ (next_mem ha (by omega))
  exact (convex_convexHull ℝ _).segment_subset (subset_convexHull ℝ _ ha) ha₁
    (he.symm ▸ mem_image_of_mem (line n a) hx)

namespace Views
variable (V : Views D c w)

/-- The left end of the scaled side, in units of the outer side. -/
def start (_V : Views D c w) (a : ℂ) (i : Fin k) : ℝ := ((D.f i c + (w:ℂ)*a-a)/dir n a).re

/-- An aligned hull side lies on the given outer supporting line. -/
def OnSide (a : ℂ) (i : Fin k) : Prop := (V.angle i:ℂ) ∈ crown n 1 ∧
  height (dir n a) (D.f i c + (w:ℂ)*a) = height (dir n a) a

theorem allowed (i : Fin k) {z : ℂ} (hz : z ∈ frame n (V.angle i)) :
    D.f i c + (w:ℂ)*z ∈ frame n 1 := by
  rw [← V.block_hull,block,view_hull V.pos] at hz
  exact convexHull_min (D.sub i) (convex_convexHull ℝ _) hz

theorem frame_eq {i : Fin k} (hi : (V.angle i:ℂ) ∈ crown n 1) :
    frame n (V.angle i) = frame n 1 := by
  unfold frame crown
  simp only [show (V.angle i:ℂ)^n = 1^n from hi]

theorem on_of_corner {v : ℂ} (hv : v ∈ crown n 1) (hi : v ∈ D.part i) :
    (V.angle i:ℂ) ∈ crown n 1 := by
  have hn := V.sides
  apply unit_crown (by omega : 0 < n) _ (Circle.norm_coe _)
  have he := V.block_hull i
  rw [block,view_hull V.pos,(V.corner hv hi).hull,view_frame V.pos] at he
  rw [he]
  exact subset_convexHull ℝ _ (show (V.angle i:ℂ) ∈ crown n (V.angle i) from rfl)

theorem start_eq (hn : 5 ≤ n) (ha : a ∈ crown n 1) (hs : V.OnSide a i) :
    D.f i c + (w:ℂ)*a = line n a (V.start a i) := by
  have ha' := crown_ne ha (by omega) one_ne_zero
  obtain ⟨b,hb⟩ := (height_eq (dir_ne hn ha')).mp hs.2
  unfold start
  rw [hb,show a + b • dir n a = line n a b from rfl,line_coord hn ha']

theorem on_left (hn : 5 ≤ n) (ha : a ∈ crown n 1) (hi : a ∈ D.part i) :
    V.OnSide a i ∧ V.start a i = 0 := by
  have he : D.f i c + (w:ℂ)*a = line n a 0 := by
    rw [(V.corner ha hi).center,line_zero]; ring
  have ha' := crown_ne ha (by omega) one_ne_zero
  exact ⟨⟨V.on_of_corner ha hi,by rw [he,line_zero]⟩,by rw [start,he,line_coord hn ha']⟩

theorem on_right (hn : 5 ≤ n) (ha : a ∈ crown n 1) (hi : a * root n ∈ D.part i) :
    V.OnSide a i ∧ V.start a i = 1-w := by
  have hv := next_mem ha (by omega)
  have he : D.f i c + (w:ℂ)*a = line n a (1-w) := by
    rw [(V.corner hv hi).center,line,real_smul,ofReal_sub,ofReal_one,dir]
    ring
  have ha' := crown_ne ha (by omega) one_ne_zero
  exact ⟨⟨V.on_of_corner hv hi,by rw [he]; exact height_line ..⟩,
    by rw [start,he,line_coord hn ha']⟩

theorem side_point (hn : 5 ≤ n) (ha : a ∈ crown n 1) (hs : V.OnSide a i) (x : ℝ) :
    D.f i c + (w:ℂ)*line n a x = line n a (V.start a i + w*x) := by
  have he := V.start_eq hn ha hs
  unfold line at *
  rw [real_smul] at he
  rw [real_smul,real_smul,ofReal_add,ofReal_mul]
  linear_combination he

theorem start_range (hn : 5 ≤ n) (ha : a ∈ crown n 1) (hs : V.OnSide a i) :
    V.start a i ∈ Icc 0 (1-w) := by
  have h (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) : V.start a i+w*x ∈ Icc 0 1 := by
    rw [← line_mem hn ha,← V.side_point hn ha hs]
    apply V.allowed
    rw [V.frame_eq hs.1]
    exact (line_mem hn ha _).mpr hx
  exact ⟨by simpa using (h 0 (by simp)).1,by linarith [(h 1 (by simp)).2]⟩

theorem contact_low (hn : 5 ≤ n) (ha : a ∈ crown n 1)
    (_hz : z ∈ frame n (V.angle i)) (he : height (dir n a) (D.f i c + (w:ℂ)*z) =
      height (dir n a) a) : Low (frame n (V.angle i)) z (dir n a) := by
  intro x hx
  have hb := side_low hn one_ne_zero ha _ (V.allowed i hx)
  rw [← he,← real_smul,← real_smul,map_add,map_add,map_smul,map_smul,add_le_add_iff_left,
    smul_eq_mul,smul_eq_mul] at hb
  exact (mul_le_mul_iff_right₀ V.pos).mp hb

theorem contact_side (hn : 5 ≤ n) (ha : a ∈ crown n 1) (hu : (V.angle i:ℂ) ∈ crown n 1)
    (hz : z ∈ frame n (V.angle i)) (he : height (dir n a) (D.f i c + (w:ℂ)*z) =
      height (dir n a) a) : V.OnSide a i := by
  have he' := (V.contact_low hn ha hz he) a (by rw [V.frame_eq hu]; exact subset_convexHull ℝ _ ha)
  rw [V.frame_eq hu] at hz
  have ht := le_antisymm (side_low hn one_ne_zero ha z hz) he'
  refine ⟨hu,?_⟩
  rw [← he,← real_smul,← real_smul,map_add,map_add,map_smul,map_smul,ht]

/-- A non-aligned contact consists of an isolated vertex of the hull. -/
theorem contact_unique (hn : 5 ≤ n) (ha : a ∈ crown n 1) (hs : ¬V.OnSide a i)
    (hz : z ∈ frame n (V.angle i)) (he : height (dir n a) (D.f i c + (w:ℂ)*z) =
      height (dir n a) a) :
    z ∈ crown n (V.angle i) ∧
    ∀ y ∈ frame n (V.angle i), height (dir n a) y = height (dir n a) z → y = z := by
  have hl := V.contact_low hn ha hz he
  have hu (y) (hy : y ∈ frame n (V.angle i)) (he' : height (dir n a) y = height (dir n a) z) :
      y = z := by
    by_contra hne
    have hf : Face (frame n (V.angle i)) z (dir n a) := ⟨hz,hl,y,hy,hne,he'⟩
    have hroot := hf.match_unit hn (Circle.norm_coe _) (crown_unit (by omega) norm_one ha)
    exact hs (V.contact_side hn ha ((show a^n = (V.angle i:ℂ)^n from hroot).symm.trans ha) hz he)
  refine ⟨?_,hu⟩
  let K := {y ∈ crown n (V.angle i) | height (dir n a) y = height (dir n a) z}
  have hsub : K ⊆ {z} := fun y hy => hu y (subset_convexHull ℝ _ hy.1) hy.2
  have hss : K.Subsingleton := fun _ hx _ hy =>
    Eq.trans (hsub hx) (Eq.symm (hsub hy))
  exact (convexHull_min (Subset.refl K) hss.convex
    (cut_hull (fun _ hy => hl _ (subset_convexHull ℝ _ hy)) hz rfl)).1

end Views
end Poly.Rotation
