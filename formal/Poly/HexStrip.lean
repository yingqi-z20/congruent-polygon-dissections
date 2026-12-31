module

public import Poly.Basic

@[expose] public section

/-! Refining the six-triangle piece of `hexagon/squares.zh.md`.

The change of variables (u,v) ↦ (u - min v 0, v) is a homeomorphism. Thus
ordinary vertical strips give a tiling with connected interiors even along
the seam v = 0. Its two linear branches give the finite polygonal witnesses.
All statements work for arbitrary real-linear oblique coordinates E.
-/

noncomputable section
namespace Poly.HexStrip
open Hepta Set

variable (E : (ℝ × ℝ) ≃L[ℝ] ℂ)

/-- The piece composed of six unit triangles in the triangular lattice. -/
def P : Set ℂ := E '' {p | -1 ≤ p.2 ∧ p.2 ≤ 2 ∧
  0 ≤ p.1 + min p.2 0 ∧ p.1 + min p.2 0 ≤ 1}

/-- The fold is invertible on the whole plane, including the seam. -/
def bend : (ℝ × ℝ) ≃ₜ ℂ where
  toFun p := E (p.1 - min p.2 0, p.2)
  invFun z := ((E.symm z).1 + min (E.symm z).2 0, (E.symm z).2)
  left_inv p := by simp
  right_inv z := by simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

@[simp]
theorem bend_apply (p : ℝ × ℝ) : bend E p = E (p.1 - min p.2 0, p.2) := rfl

def band (a b : ℝ) : Set ℂ := bend E '' (Icc a b ×ˢ Icc (-1) 2)

theorem mem_band (a b : ℝ) (p : ℝ × ℝ) :
    E p ∈ band E a b ↔ -1 ≤ p.2 ∧ p.2 ≤ 2 ∧
      a ≤ p.1 + min p.2 0 ∧ p.1 + min p.2 0 ≤ b := by
  rw [band, Homeomorph.image_eq_preimage_symm]
  change (((E.symm (E p)).1 + min (E.symm (E p)).2 0, (E.symm (E p)).2)
    ∈ Icc a b ×ˢ Icc (-1) 2) ↔ _
  simp only [E.symm_apply_apply, mem_prod, mem_Icc]
  tauto

theorem P_eq_band : P E = band E 0 1 := by
  ext z
  obtain ⟨p,rfl⟩ := E.surjective z
  rw [P, E.injective.mem_set_image, mem_band]
  rfl

theorem interior_band (a b : ℝ) :
    interior (band E a b) = bend E '' (Ioo a b ×ˢ Ioo (-1) 2) := by
  rw [band, ← Homeomorph.image_interior, interior_prod_eq, interior_Icc, interior_Icc]

theorem band_connected {a b : ℝ} (hab : a < b) :
    IsPathConnected (interior (band E a b)) := by
  rw [interior_band]
  apply IsPathConnected.image _ (bend E).continuous
  exact ((convex_Ioo _ _).prod (convex_Ioo _ _)).isPathConnected
    ((nonempty_Ioo.mpr hab).prod (nonempty_Ioo.mpr (by norm_num)))

/-- In each branch, the inverse change of coordinates is a linear shear. -/
private def shear (r : ℝ) : (ℝ × ℝ) →ₗ[ℝ] ℝ × ℝ where
  toFun p := (p.1 - r*p.2, p.2)
  map_add' p q := by simp [mul_add]; ring
  map_smul' r' p := by simp; ring

private theorem rectangle {a b c d : ℝ} (hab : a < b) (hcd : c < d)
    (r : ℝ) (hr : ∀ y ∈ Icc c d, min y 0 = r*y) :
    Cell (bend E '' (Icc a b ×ˢ Icc c d)) := by
  constructor
  · let L := E.toLinearEquiv.toLinearMap.comp (shear r)
    have he : bend E '' (Icc a b ×ˢ Icc c d) = L '' (Icc a b ×ˢ Icc c d) := by
      apply image_congr
      intro p hp
      rw [bend_apply, hr p.2 hp.2]
      rfl
    refine ⟨_, (((finite_singleton b).insert a).prod ((finite_singleton d).insert c)).image L, ?_⟩
    rw [he, ← L.image_convexHull, convexHull_prod, convexHull_pair, convexHull_pair,
      segment_eq_Icc hab.le, segment_eq_Icc hcd.le]
  · rw [← Homeomorph.image_interior, interior_prod_eq, interior_Icc, interior_Icc]
    exact ((nonempty_Ioo.mpr hab).prod (nonempty_Ioo.mpr hcd)).image _

theorem band_region {a b : ℝ} (hab : a < b) : Region (band E a b) := by
  have lo := rectangle E hab (show (-1 : ℝ) < 0 by norm_num) 1
    (fun y hy => (min_eq_left hy.2).trans (one_mul y).symm)
  have hi := rectangle E hab (show (0 : ℝ) < 2 by norm_num) 0
    (fun y hy => (min_eq_right hy.1).trans (zero_mul y).symm)
  refine ⟨_, (finite_singleton (bend E '' (Icc a b ×ˢ Icc 0 2))).insert
    (bend E '' (Icc a b ×ˢ Icc (-1) 0)), ?_, ?_⟩
  · intro C hC
    rcases (mem_insert_iff.mp hC) with rfl | h
    · exact lo
    · rw [mem_singleton_iff] at h
      exact h.symm ▸ hi
  · rw [sUnion_pair, ← image_union, ← prod_union, Icc_union_Icc_eq_Icc (by norm_num)
      (by norm_num)]
    rfl

theorem band_nonconvex {a b : ℝ} (hab : a < b) : ¬ Convex ℝ (band E a b) := by
  intro hc
  have hp : E (b+1,-1) ∈ band E a b := by
    rw [mem_band]
    change -1 ≤ (-1 : ℝ) ∧ (-1 : ℝ) ≤ 2 ∧
      a ≤ b + 1 + min (-1 : ℝ) 0 ∧ b + 1 + min (-1 : ℝ) 0 ≤ b
    rw [min_eq_left (by norm_num)]
    exact ⟨le_rfl, by norm_num, by linarith, by linarith⟩
  have hq : E (b,1) ∈ band E a b := by
    rw [mem_band]
    norm_num
    exact hab.le
  have hm := hc hp hq (show (0:ℝ) ≤ 1/2 by norm_num) (show (0:ℝ) ≤ 1/2 by norm_num)
    (by norm_num)
  rw [← map_smul E, ← map_smul E, ← map_add, mem_band] at hm
  norm_num at hm
  linarith

/-- The isometries are horizontal translations in oblique coordinates. -/
def slide (t : ℕ) (i : Fin t) : Iso := IsometryEquiv.addLeft (E (i.val / (t:ℝ), 0))

theorem slide_band (t : ℕ) (i : Fin t) :
    slide E t i '' band E 0 (1 / t) =
      band E (i.val / (t:ℝ)) ((i.val + 1 : ℝ) / t) := by
  rw [add_div]
  change IsometryEquiv.addLeft (E _) '' _ = _
  ext z
  obtain ⟨p,rfl⟩ := E.surjective z
  let a : ℝ := i.val / (t:ℝ)
  rw [mem_band]
  constructor
  · rintro ⟨q,hq,h⟩
    obtain ⟨r,rfl⟩ := E.surjective q
    rw [IsometryEquiv.addLeft_apply, ← map_add] at h
    obtain rfl := E.injective h
    rw [mem_band] at hq
    simp only [Prod.fst_add, Prod.snd_add, zero_add]
    exact ⟨hq.1, hq.2.1, by linarith [hq.2.2.1], by linarith [hq.2.2.2]⟩
  · rintro ⟨hy,hy',hx,hx'⟩
    refine ⟨E (p.1 - a,p.2),?_,?_⟩
    · rw [mem_band]
      dsimp [a]
      exact ⟨hy,hy',by linarith,by linarith⟩
    · rw [IsometryEquiv.addLeft_apply, ← map_add]
      congr 1
      ext <;> simp [a]

theorem subinterval {t : ℕ} (ht : 1 ≤ t) {x : ℝ} :
    (∃ i : Fin t, (i.val : ℝ) / t ≤ x ∧ x ≤ (i.val + 1 : ℝ) / t) ↔
    0 ≤ x ∧ x ≤ 1 := by
  have hpos : (0 : ℝ) < t := by exact_mod_cast ht
  simp only [div_le_iff₀ hpos, le_div_iff₀ hpos]
  constructor
  · rintro ⟨i,h,h'⟩
    have hi : (i.val : ℝ) + 1 ≤ t := by exact_mod_cast i.isLt
    constructor
    · exact nonneg_of_mul_nonneg_left (le_trans (Nat.cast_nonneg _) h) hpos
    · exact (mul_le_mul_iff_left₀ hpos).mp (by rw [one_mul]; exact h'.trans hi)
  · rintro ⟨hx,hx'⟩
    rcases hx'.eq_or_lt with rfl | h
    · refine ⟨⟨t - 1, by omega⟩, ?_, ?_⟩ <;> rw [one_mul] <;> dsimp <;>
        rw [Nat.cast_sub ht, Nat.cast_one] <;> linarith
    · have h0 := mul_nonneg hx hpos.le
      have hl : x * t < t := by simpa using mul_lt_mul_of_pos_right h hpos
      exact ⟨⟨⌊x * t⌋₊, (Nat.floor_lt h0).mpr hl⟩,
        Nat.floor_le h0, (Nat.lt_floor_add_one _).le⟩

private theorem disjoint_band {a b c d : ℝ} (h : b ≤ c) :
    Disjoint (interior (band E a b)) (interior (band E c d)) := by
  rw [interior_band, interior_band, disjoint_image_iff (bend E).injective]
  exact Set.disjoint_left.mpr fun _ hp hq => (hp.1.2.trans_le h).not_ge hq.1.1.le

/-- A tiling by explicit translates, with the boundary lines included on both sides. -/
theorem subdivide_band (t : ℕ) (ht : 1 ≤ t) :
    Tiling (P E) (fun i => slide E t i '' band E 0 (1 / t)) := by
  simp_rw [slide_band]
  constructor
  · rw [P_eq_band]
    ext z
    obtain ⟨p,rfl⟩ := E.surjective z
    simp only [mem_iUnion, mem_band, exists_and_left, subinterval ht]
  · intro i j hij
    have hpos : (0 : ℝ) < t := by exact_mod_cast ht
    have aux {i j : Fin t} (h : i < j) : ((i.val : ℝ) + 1) / t ≤ j.val / (t:ℝ) := by
      apply div_le_div_of_nonneg_right _ hpos.le
      exact_mod_cast (show i.val + 1 ≤ j.val from h)
    rcases lt_or_gt_of_ne hij with h | h
    · exact disjoint_band E (aux h)
    · exact (disjoint_band E (aux h)).symm

theorem subdivide_connected (t : ℕ) (ht : 1 ≤ t) :
    ∃ (Q : Set ℂ) (f : Fin t → Iso), Region Q ∧ IsPathConnected (interior Q) ∧
      ¬ Convex ℝ Q ∧ Tiling (P E) (fun i => f i '' Q) := by
  have hp : (0 : ℝ) < 1 / t := one_div_pos.mpr (by exact_mod_cast ht)
  exact ⟨_,slide E t,band_region E hp,band_connected E hp,
    band_nonconvex E hp,subdivide_band E t ht⟩

theorem subdivide (t : ℕ) (ht : 1 ≤ t) :
    ∃ (Q : Set ℂ) (f : Fin t → Iso), Region Q ∧
      (interior Q).Nonempty ∧ Tiling (P E) (fun i => f i '' Q) := by
  obtain ⟨Q,f,hQ,hc,_,h⟩ := subdivide_connected E t ht
  exact ⟨Q,f,hQ,hc.nonempty,h⟩

end Poly.HexStrip
