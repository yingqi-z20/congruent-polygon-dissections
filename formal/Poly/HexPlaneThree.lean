module

public import Poly.HexPlaneTriple

@[expose] public section

/-!
# Three congruent parallelograms per piece

The two-piece construction of `hexagon/three.zh.md` in 60-degree coordinates,
followed by the full sufficient direction for every positive piece count.
-/

noncomputable section
namespace Poly
open Set Hepta

namespace HexPlane

/-- After recentering the side-two board, the coordinates in the manuscript
become `(x-2, 2-y)` in our 60-degree basis. Two convex regions describe
the half to the left of the broken dividing line. -/
def half : Set ℂ :=
  (H 2 ∩ (X ⁻¹' Iic 0 ∩ Z ⁻¹' Ici (-1))) ∪ (H 2 ∩ Z ⁻¹' Ici 1)

theorem half_mem (z : ℂ) : z ∈ half ↔ z ∈ H 2 ∧
    ((X z ≤ 0 ∧ -1 ≤ Z z) ∨ 1 ≤ Z z) := by
  simp only [half, mem_union, mem_inter_iff, mem_preimage, mem_Iic, mem_Ici, and_or_left]

/-- In both parts, the same center lies in the interior. Thus even at
the common seam all interior points can be joined to it by a segment. -/
theorem union_connected {S T : Set ℂ} {c : ℂ} (hs : Convex ℝ S)
    (ht : Convex ℝ T) (hcs : c ∈ interior S) (hct : c ∈ interior T) :
    IsPathConnected (interior (S ∪ T)) := by
  have hc : c ∈ interior (S ∪ T) := interior_mono subset_union_left hcs
  refine StarConvex.isPathConnected ?_ hc
  intro y hy a b ha hb hab
  rcases ha.eq_or_lt with h | h
  · subst a
    rw [zero_add] at hab
    simpa [hab] using hy
  · rcases interior_subset hy with h' | h'
    · exact interior_mono subset_union_left
        (hs.combo_interior_closure_mem_interior hcs (subset_closure h') h hb hab)
    · exact interior_mono subset_union_right
        (ht.combo_interior_closure_mem_interior hct (subset_closure h') h hb hab)

theorem half_connected : IsPathConnected (interior half) := by
  apply union_connected (c := E (-1,-1/2))
  · exact (H_convex _).inter (((convex_Iic _).linear_preimage X.toLinearMap).inter
      ((convex_Ici _).linear_preimage Z.toLinearMap))
  · exact (H_convex _).inter ((convex_Ici _).linear_preimage Z.toLinearMap)
  all_goals
    norm_num [interior_inter, H_interior, X.interior_preimage X_surj,
      Z.interior_preimage Z_surj, interior_Iic, interior_Ici]

/-- All three constituents have lengths 1 and 2 and acute angle 60°. -/
theorem half_triple : Triple half := by
  let f : Fin 3 → Iso := ![place 0 (-2,0), place 2 (-1,2), place 11 (-2,0)]
  let u : Fin 3 → ℝ → ℝ → ℝ × ℝ :=
    ![fun x y => (x+2,y), fun x y => (x+1,1-x-y), fun x y => (x+y+2,-y)]
  refine ⟨1,2,f,zero_lt_one,by norm_num,para_tiling u ?_ ?_ ?_⟩
  · intro i x y
    fin_cases i <;> simp [f,u,place_E,perm] <;> ring
  · intro x y
    simp only [half_mem, H, mem_inter_iff, mem_preimage, mem_Icc, X_E,Y_E,Z_E]
    constructor
    · rintro ⟨h,hs⟩
      by_cases h₀ : x ≤ -1 ∧ 0 ≤ y
      · refine ⟨0,?_⟩
        norm_num [u]
        exact ⟨⟨by linarith,by linarith⟩,by linarith,by linarith⟩
      by_cases h₁ : -1 ≤ x ∧ x ≤ 0 ∧ -1 ≤ x+y
      · refine ⟨1,?_⟩
        norm_num [u]
        rcases hs with hs | hs <;> exact ⟨⟨by linarith,by linarith⟩,by linarith,by linarith⟩
      · refine ⟨2,?_⟩
        norm_num [u]
        push Not at h₀ h₁
        by_cases h' : x ≤ -1
        · have := h₀ h'
          exact ⟨⟨by linarith,by linarith⟩,by linarith,by linarith⟩
        · rcases hs with ⟨hx,hz⟩ | hz
          · have := h₁ (by linarith) hx
            exact ⟨⟨by linarith,by linarith⟩,by linarith,by linarith⟩
          · exact ⟨⟨by linarith,by linarith⟩,by linarith,by linarith⟩
    · rintro ⟨i,hi⟩
      fin_cases i <;> norm_num [u] at hi
      all_goals
        refine ⟨⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩,
          by linarith,by linarith⟩,?_⟩
        first | exact Or.inl ⟨by linarith,by linarith⟩ | exact Or.inr (by linarith)
  · intro i j hij x y hi hi' hj hj'
    fin_cases i <;> fin_cases j <;> norm_num [u] at hi hi' hj hj' hij <;> linarith

private theorem half_separation {z : ℂ} (h : z ∈ interior half) :
    -1 < Z z ∧ (Z z < 1 → X z < 0) := by
  have h₁ : half ⊆ Z ⁻¹' Ici (-1) := by
    intro w hw
    rcases ((half_mem w).mp hw).2 with h' | h'
    · exact h'.2
    · exact le_trans (by norm_num : (-1 : ℝ) ≤ 1) h'
  have hw := interior_mono h₁ h
  rw [Z.interior_preimage Z_surj, interior_Ici] at hw
  refine ⟨hw,fun hz => ?_⟩
  have h₂ : interior half ∩ (Z ⁻¹' Iio 1) ⊆ X ⁻¹' Iic 0 := by
    rintro w ⟨hw,hw'⟩
    exact (((half_mem w).mp (interior_subset hw)).2.resolve_right
      (not_le.mpr hw')).1
  have hx := interior_maximal h₂ (isOpen_interior.inter (isOpen_Iio.preimage Z.continuous))
    (show z ∈ _ from ⟨h,hz⟩)
  rwa [X.interior_preimage X_surj, interior_Iic] at hx

/-- The two halves differ by a half-turn. -/
def halfTurn : Iso := IsometryEquiv.subLeft 0

@[simp] theorem halfTurn_apply (z : ℂ) : halfTurn z = -z := zero_sub z

theorem half_tiling : Tiling (H 2)
    (fun i : Fin 2 => (![IsometryEquiv.refl ℂ,halfTurn] i) '' half) := by
  have hneg (z : ℂ) : -z ∈ H 2 ↔ z ∈ H 2 := by
    simp only [H,mem_inter_iff,mem_preimage,mem_Icc,map_neg]
    constructor <;> intro h <;>
      exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩,by linarith,by linarith⟩
  have hmem (z : ℂ) : z ∈ halfTurn '' half ↔ -z ∈ half := by
    exact (show z ∈ halfTurn '' half ↔ halfTurn (-z) ∈ halfTurn '' half by simp).trans
      halfTurn.injective.mem_set_image
  constructor
  · ext z
    rw [mem_iUnion]
    constructor
    · rintro ⟨i,hi⟩
      fin_cases i
      · change z ∈ id '' half at hi
        rw [image_id] at hi
        exact ((half_mem _).mp hi).1
      · exact (hneg z).mp ((half_mem _).mp ((hmem _).mp hi)).1
    · intro h
      by_cases h₀ : (X z ≤ 0 ∧ -1 ≤ Z z) ∨ 1 ≤ Z z
      · exact ⟨0, z, (half_mem z).mpr ⟨h,h₀⟩, rfl⟩
      · refine ⟨1, (hmem z).mpr ((half_mem _).mpr ⟨(hneg _).mpr h, ?_⟩)⟩
        rw [map_neg, map_neg]
        by_cases hx : X z ≤ 0
        · exact Or.inr (by linarith [not_le.mp (fun hz => h₀ (Or.inl ⟨hx,hz⟩))])
        · exact Or.inl ⟨by linarith, by linarith [not_le.mp (fun hz => h₀ (Or.inr hz))]⟩
  · have hd : Disjoint (interior half) (interior (halfTurn '' half)) := by
      rw [← iso_int]
      apply disjoint_left.mpr
      rintro _ hp ⟨z,hz,rfl⟩
      have h₁ := half_separation hp
      have h₂ := half_separation hz
      rw [halfTurn_apply, map_neg, map_neg] at h₁
      linarith [h₁.2 (by linarith [h₂.1]), h₂.2 (by linarith [h₁.1])]
    intro i j hij
    fin_cases i <;> fin_cases j <;> norm_num at hij
    · change Disjoint (interior (id '' half)) _
      rw [image_id]
      exact hd
    · change Disjoint _ (interior (id '' half))
      rw [image_id]
      exact hd.symm

theorem three_two : ThreeDissection 2 := by
  obtain ⟨f,h⟩ := shrink_tiling zero_lt_two half_tiling
  rw [shrink_H zero_lt_two] at h
  exact three_of_tiling f h (Fintype.card_fin _)
    (shrink_connected half_connected zero_lt_two) (half_triple.shrink zero_lt_two)

end HexPlane

open HexPlane

/-- The full positive direction of `hexagon/three.zh.md`. Each prototype
has path connected interior and a dissection into three congruent closed
parallelograms with disjoint interiors. -/
theorem hexagon_three_sufficient {k : ℕ} (hk : 0 < k)
    (h : k = 1 ∨ k = 2 ∨ 3 ∣ k ∨ ∃ s : ℕ, 2 ≤ s ∧ s^2 ∣ k) :
    ThreeDissection k := by
  rcases h with rfl | rfl | ⟨t,rfl⟩ | ⟨s,hs,t,rfl⟩
  · exact three_one
  · exact three_two
  · exact three_triple t (Nat.pos_of_mul_pos_left hk)
  · rw [mul_comm]
    exact three_square_factor s t hs (Nat.pos_of_mul_pos_left hk)

/-- In particular all positive multiples of three are possible. -/
theorem hexagon_multiple_three (t : ℕ) (ht : 1 ≤ t) : Splits 6 (3*t) :=
  (three_triple t ht).splits

end Poly
