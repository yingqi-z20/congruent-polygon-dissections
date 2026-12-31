module

public import Poly.HexPlaneTile
public import Poly.HexGrid
public import Poly.HexStripBoundary

@[expose] public section

/-!
# A square factor suffices for a congruent dissection of the regular hexagon

This closes the construction in `hexagon/squares.zh.md` under the common
finite polygonal union model. In the exceptional chain `s = 4`, take the
board of side 2 and split each tile into `4*t` strips.
-/

noncomputable section
namespace Poly
open Set Hepta

namespace HexPlane
open HexGrid HexStrip

/-- The radius used before normalizing the whole board. -/
def side (s : ℕ) : ℕ := if s = 4 then 2 else s

/-- Number of parallel strips cut from each six-cell piece. -/
def strips (s t : ℕ) : ℕ := if s = 4 then 4*t else t

theorem side_ge {s : ℕ} (hs : 2 ≤ s) : 2 ≤ side s := by
  unfold side
  split <;> omega

theorem strips_ge (s : ℕ) {t : ℕ} (ht : 1 ≤ t) : 1 ≤ strips s t := by
  unfold strips
  split <;> omega

theorem strip_count (s t : ℕ) : side s ^ 2 * strips s t = t * s ^ 2 := by
  unfold side strips
  by_cases h : s = 4 <;> simp [h] <;> ring

theorem board_tiling (s : ℕ) (hs : 2 ≤ s) :
    ∃ f : Fin (side s ^ 2) → Pose,
      Tiling (frame 6 (side s)) (fun i => motion (f i) '' P E) := by
  have h4 : side s ≠ 4 := by unfold side; split <;> omega
  obtain ⟨f,e,he⟩ := grid (side s) (side_ge hs) h4
  exact ⟨f, transport (by have := side_ge hs; omega) prot_valid prototype_eq f e he⟩

/-- The exact prototype in the unit circumradius convention. -/
def piece (s t : ℕ) : Set ℂ :=
  (fun z : ℂ => (side s : ℂ)⁻¹ * z) '' band E 0 (1 / strips s t)

/-- One plane isometry per whole piece after the global change of scale. -/
theorem piece_tiling (s t : ℕ) (hs : 2 ≤ s) (ht : 1 ≤ t) :
    ∃ f : Fin (t * s ^ 2) → Iso, Tiling (frame 6 1) (fun i => f i '' piece s t) := by
  obtain ⟨f,hf⟩ := board_tiling s hs
  have hside : (side s : ℂ) ≠ 0 := by
    exact_mod_cast (show side s ≠ 0 by have := side_ge hs; omega)
  let u := Homeomorph.mulLeft₀ (side s : ℂ) hside
  let Q := band E 0 (1 / strips s t)
  let A := Fin (side s ^ 2) × Fin (strips s t)
  let g : A → Iso := fun ij => (slide E (strips s t) ij.2).trans (motion (f ij.1))
  have h : Tiling (frame 6 (side s)) (fun i => g i '' Q) :=
    refine_copies (strips_ge s ht) f hf
  have hc : Fintype.card A = t * s ^ 2 := by
    simp only [A,Fintype.card_prod,Fintype.card_fin,strip_count]
  let e := (Fintype.equivFinOfCardEq hc).symm
  refine ⟨fun i => scaledIso hside (g (e i)), ?_⟩
  have h' := (h.reindex e).homeo u.symm
  have he : u.symm '' frame 6 (side s) = frame 6 1 := by
    rw [← scale_frame 6 hside]
    exact u.toEquiv.symm_image_image _
  have hg (i : A) : scaledIso hside (g i) '' piece s t = u.symm '' (g i '' Q) := by
    change scaledIso hside (g i) '' (u.symm '' Q) = _
    rw [image_image,image_image]
    apply image_congr
    intro z _
    change u.symm (g i (u (u.symm z))) = _
    rw [u.apply_symm_apply]
  rw [he] at h'
  simp_rw [hg]
  exact h'

def contract {s : ℂ} (hs : s ≠ 0) : ℂ ≃ₗ[ℝ] ℂ where
  toFun z := s⁻¹ * z
  invFun z := s * z
  map_add' _ _ := mul_add _ _ _
  map_smul' _ _ := by simp [Complex.real_smul]; ring
  left_inv _ := mul_inv_cancel_left₀ hs _
  right_inv _ := inv_mul_cancel_left₀ hs _

/-- Axial coordinates scaled by the reciprocal of the board radius. -/
def unitBasis {s : ℕ} (hs : 2 ≤ s) : (ℝ × ℝ) ≃L[ℝ] ℂ :=
  E.trans (contract (s := (side s : ℂ))
    (by exact_mod_cast (show side s ≠ 0 by have := side_ge hs; omega))).toContinuousLinearEquiv

theorem piece_eq_band {s : ℕ} (t : ℕ) (hs : 2 ≤ s) :
    piece s t = band (unitBasis hs) 0 (1 / strips s t) := by
  rw [piece, band, image_image]
  rfl

theorem width_pos (s : ℕ) {t : ℕ} (ht : 1 ≤ t) : (0 : ℝ) < 1 / strips s t :=
  one_div_pos.mpr (by exact_mod_cast strips_ge s ht)

/-- The six boundary segments, in cyclic order. -/
theorem piece_frontier (s t : ℕ) (hs : 2 ≤ s) (ht : 1 ≤ t) :
    let F := unitBasis hs
    let b : ℝ := 1 / strips s t
    frontier (piece s t) =
      segment ℝ (F (0,0)) (F (1,-1)) ∪
      segment ℝ (F (1,-1)) (F (b+1,-1)) ∪
      segment ℝ (F (b+1,-1)) (F (b,0)) ∪
      segment ℝ (F (b,0)) (F (b,2)) ∪
      segment ℝ (F (b,2)) (F (0,2)) ∪
      segment ℝ (F (0,2)) (F (0,0)) := by
  rw [piece_eq_band t hs]
  simpa only [zero_add] using frontier_band (unitBasis hs) (width_pos s ht)

end HexPlane

open HexPlane HexStrip

/-- A fully specified prototype, with path connected interior and a genuine
indentation. Its six sides are given by `HexPlane.piece_frontier`. -/
theorem hexagon_square_factor_witness (s t : ℕ) (hs : 2 ≤ s) (ht : 1 ≤ t) :
    ∃ D : Dissection 6 (t*s^2), D.P = piece s t ∧ IsPathConnected (interior D.P) ∧
      ¬ Convex ℝ D.P := by
  obtain ⟨f,h⟩ := piece_tiling s t hs ht
  have hR : Region (piece s t) := by
    rw [piece_eq_band t hs]
    exact band_region _ (width_pos s ht)
  have hC : IsPathConnected (interior (piece s t)) := by
    rw [piece_eq_band t hs]
    exact band_connected _ (width_pos s ht)
  have hN : ¬ Convex ℝ (piece s t) := by
    rw [piece_eq_band t hs]
    exact band_nonconvex _ (width_pos s ht)
  exact ⟨⟨_,f,hR,hC.nonempty,h.cover,h.apart⟩,rfl,hC,hN⟩

/-- A regular hexagon admits any positive number of congruent pieces
divisible by a nontrivial square. -/
theorem hexagon_square_factor (s t : ℕ) (hs : 2 ≤ s) (ht : 1 ≤ t) :
    Splits 6 (t * s^2) :=
  ⟨(hexagon_square_factor_witness s t hs ht).choose⟩

theorem hexagon_of_square_dvd {s k : ℕ} (hs : 2 ≤ s) (hk : 0 < k) (h : s ^ 2 ∣ k) :
    Splits 6 k := by
  obtain ⟨t,rfl⟩ := h
  have ht : 1 ≤ t := Nat.pos_of_mul_pos_left hk
  rw [mul_comm]
  exact hexagon_square_factor s t hs ht

end Poly
