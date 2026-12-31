module

public import Poly.HexPlaneRect

@[expose] public section

/-! The square-factor, multiple-of-three and one-piece constructions of
`hexagon/three.zh.md`. All three use the same axial parallelogram family. -/

noncomputable section
namespace Poly.HexPlane
open Set Hepta HexStrip

/-- The short leg of the folded strip is a reflected copy of either of
the two equal halves of the long leg. -/
theorem band_triple {b : ℝ} (hb : 0 < b) : Triple (band E 0 b) := by
  let f : Fin 3 → Iso := ![place 11 (0,0), place 0 (0,0), place 0 (0,1)]
  let u : Fin 3 → ℝ → ℝ → ℝ × ℝ :=
    ![fun x y => (x+y,-y), fun x y => (x,y), fun x y => (x,y-1)]
  refine ⟨b,1,f,hb,zero_lt_one,para_tiling u ?_ ?_ ?_⟩
  · intro i x y
    fin_cases i <;> simp [f, u, place_E, perm]
  · intro x y
    rw [mem_band]
    dsimp only
    constructor
    · rintro ⟨hy,hy',hx,hx'⟩
      rcases le_total y 0 with h | h
      · rw [min_eq_left h] at hx hx'
        exact ⟨0,⟨hx,hx'⟩,⟨neg_nonneg.mpr h,by change -y ≤ 1; linarith⟩⟩
      · rw [min_eq_right h, add_zero] at hx hx'
        rcases le_total y 1 with h₁ | h₁
        · exact ⟨1,⟨hx,hx'⟩,⟨h,h₁⟩⟩
        · exact ⟨2,⟨hx,hx'⟩,⟨sub_nonneg.mpr h₁,by change y - 1 ≤ 1; linarith⟩⟩
    · rintro ⟨i,hi⟩
      fin_cases i <;> norm_num [u] at hi
      · rw [min_eq_left (by linarith : y ≤ 0)]
        exact ⟨by linarith,by linarith,hi.1⟩
      all_goals
        rw [min_eq_right (by linarith : 0 ≤ y), add_zero]
        exact ⟨by linarith,by linarith,hi.1⟩
  · intro i j hij x y hi hi' hj hj'
    fin_cases i <;> fin_cases j <;> norm_num [u] at hi hi' hj hj' hij <;> linarith

theorem three_square_factor (s t : ℕ) (hs : 2 ≤ s) (ht : 1 ≤ t) :
    ThreeDissection (t*s^2) := by
  obtain ⟨D,hD,hc,_⟩ := hexagon_square_factor_witness s t hs ht
  refine ⟨D,hc,?_⟩
  have hside : 0 < (side s : ℝ) := by
    exact_mod_cast (show 0 < side s by have := side_ge hs; omega)
  rw [hD, piece]
  simpa only [shrink, Complex.ofReal_natCast] using (band_triple (width_pos s ht)).shrink hside

/-- The three translates of rotated rhombi tile the regular hexagon. -/
def rhombi : Fin 3 → Iso :=
  ![place 0 (-1,0), place 6 (0,1), place 8 (1,-1)]

theorem rhombus_tiling : Tiling (frame 6 1) (fun i => rhombi i '' para 1 1) := by
  let u : Fin 3 → ℝ → ℝ → ℝ × ℝ :=
    ![fun x y => (x+1,y), fun x y => (1-x-y,x), fun x y => (y+1,-x-y)]
  rw [← H_one]
  apply para_tiling u
  · intro i x y
    fin_cases i <;> simp [rhombi, u, place_E, perm] <;> ring
  · intro x y
    simp only [H, mem_inter_iff, mem_preimage, X_E, Y_E, Z_E, mem_Icc]
    constructor
    · intro h
      rcases le_total x 0 with hx | hx
      · rcases le_total 0 y with hy | hy
        · refine ⟨0,?_⟩
          norm_num [u]
          exact ⟨⟨by linarith,by linarith⟩,hy,h.2.1.2⟩
        · refine ⟨2,?_⟩
          norm_num [u]
          exact ⟨⟨by linarith,by linarith⟩,by linarith,by linarith⟩
      · rcases le_total 0 (x+y) with hxy | hxy
        · refine ⟨1,?_⟩
          norm_num [u]
          exact ⟨⟨by linarith,by linarith⟩,hx,h.1.2⟩
        · refine ⟨2,?_⟩
          norm_num [u]
          exact ⟨⟨by linarith,by linarith⟩,by linarith,by linarith⟩
    · rintro ⟨i,hi⟩
      fin_cases i <;> norm_num [u] at hi <;>
        exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩,by linarith,by linarith⟩
  · intro i j hij x y hi hi' hj hj'
    fin_cases i <;> fin_cases j <;> norm_num [u] at hi hi' hj hj' hij <;> linarith

theorem three_one : ThreeDissection 1 := by
  have ht : Triple (frame 6 1) := ⟨1,1,rhombi,zero_lt_one,zero_lt_one,rhombus_tiling⟩
  have hc : IsPathConnected (interior (frame 6 1)) := by
    rw [← H_one]
    apply (H_convex _).interior.isPathConnected
    rw [H_interior]
    exact ⟨0, by norm_num⟩
  apply three_of_tiling (fun _ : Fin 1 => IsometryEquiv.refl ℂ) _ (Fintype.card_fin _) hc ht
  refine ⟨?_, fun i j h => (h (Subsingleton.elim i j)).elim⟩
  change (⋃ _ : Fin 1, id '' frame 6 1) = _
  rw [iUnion_const, image_id]

/-- Cut a parallelogram into `t` equal translates parallel to its second side. -/
def cutPara (a : ℝ) (t : ℕ) (i : Fin t) : Iso :=
  place 0 (i.val * (a/t), 0)

theorem cutPara_tiling {a b : ℝ} (ha : 0 < a) {t : ℕ} (ht : 1 ≤ t) :
    Tiling (para a b) (fun i => cutPara a t i '' para (a/t) b) := by
  let w := a / (t:ℝ)
  have ht' : 0 < (t:ℝ) := by exact_mod_cast ht
  have hw : 0 < w := div_pos ha ht'
  have he : (t:ℝ) * w = a := mul_div_cancel₀ a ht'.ne'
  let u : Fin t → ℝ → ℝ → ℝ × ℝ := fun i x y => (x - i.val*w,y)
  apply para_tiling u
  · intro i x y
    simp [u,w,cutPara,place_E,perm]
  · intro x y
    rw [mem_para]
    dsimp only
    constructor
    · rintro ⟨⟨hx,hx'⟩,hy⟩
      rcases hx'.eq_or_lt with rfl | h
      · refine ⟨⟨t-1,by omega⟩,?_,hy⟩
        change (x - ((t-1 : ℕ) : ℝ)*w) ∈ Icc 0 w
        rw [Nat.cast_sub ht, Nat.cast_one, sub_mul, he, one_mul, sub_sub_cancel]
        exact ⟨hw.le,le_rfl⟩
      · have h₀ := div_nonneg hx hw.le
        have hn : ⌊x/w⌋₊ < t := (Nat.floor_lt h₀).mpr ((div_lt_iff₀ hw).mpr (he ▸ h))
        refine ⟨⟨⌊x/w⌋₊,hn⟩,?_,hy⟩
        change (x - (⌊x/w⌋₊:ℝ)*w) ∈ Icc 0 w
        have h₁ := (le_div_iff₀ hw).mp (Nat.floor_le h₀)
        have h₂ := (div_lt_iff₀ hw).mp (Nat.lt_floor_add_one (x / w))
        exact ⟨sub_nonneg.mpr h₁,by linarith⟩
    · rintro ⟨i,hi,hy⟩
      change (x - i.val*w) ∈ Icc 0 w at hi
      have hie : (i.val : ℝ) + 1 ≤ t := by exact_mod_cast i.isLt
      have hil := mul_le_mul_of_nonneg_right hie hw.le
      have hi₀ := mul_nonneg (Nat.cast_nonneg i.val) hw.le
      exact ⟨⟨by linarith [hi.1],by linarith [hi.2]⟩,hy⟩
  · intro i j hij x _ hi _ hj _
    change (x - i.val*w) ∈ Ioo 0 w at hi
    change (x - j.val*w) ∈ Ioo 0 w at hj
    have bounds {k l : Fin t} (h : k < l) :
        ((k.val : ℝ) + 1) * w ≤ l.val * w :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast (show k.val + 1 ≤ l.val from h)) hw.le
    rcases lt_or_gt_of_ne hij with h | h
    · linarith [bounds h,hi.2,hj.1]
    · linarith [bounds h,hi.1,hj.2]

/-- The exact common tile for both the triple and swept-strip constructions. -/
theorem rhombus_subdivision (t : ℕ) (ht : 1 ≤ t) :
    ∃ f : Fin 3 × Fin t → Iso, Tiling (frame 6 1) (fun i => f i '' para (1/t) 1) := by
  refine ⟨fun ij => (cutPara 1 t ij.2).trans (rhombi ij.1), ?_⟩
  have h := Tiling.bind
    (B := fun i j => rhombi i '' (cutPara 1 t j '' para (1/t) 1)) rhombus_tiling
    (fun i => (cutPara_tiling zero_lt_one ht).image (rhombi i))
  simp only [image_image] at h
  exact h

theorem three_triple (t : ℕ) (ht : 1 ≤ t) : ThreeDissection (3*t) := by
  have ha : (0:ℝ) < 1/t := one_div_pos.mpr (by exact_mod_cast ht)
  have h₃ : Triple (para (1/t) 1) :=
    ⟨_,1,cutPara _ 3,div_pos ha (by norm_num),zero_lt_one,cutPara_tiling ha (by decide)⟩
  obtain ⟨f,hf⟩ := rhombus_subdivision t ht
  exact three_of_tiling f hf (by simp) (para_connected ha zero_lt_one) h₃

end Poly.HexPlane
