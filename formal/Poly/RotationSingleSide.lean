module

public import Poly.RotationProfiles

@[expose] public section

/-! Oblique endpoint equations in the singly occupied case. A vertex-only
contact contributes no endpoint in either of the two selected directions.
The remaining pieces contribute translates of their common profiles. -/

noncomputable section
namespace Poly.Rotation
open Set Hepta Complex
open scoped Classical

variable {n k : ℕ} {D : Dissection n k} {c a z : ℂ} {w : ℝ} {i : Fin k}

private theorem isolated_zero (hn : 5 ≤ n) (u : Circle) (ha : a ∈ crown n 1)
    (hz : z ∈ crown n u) (hl : Low (frame n u) z (dir n a))
    (hu : ∀ y ∈ frame n u, height (dir n a) y = height (dir n a) z → y = z)
    (b : Bool) : tip (frame n u) z (adj n b (dir n a)) = 0 := by
  have hn' : 0 < n := by omega
  have hd := dir_ne hn (crown_ne ha hn' one_ne_zero)
  have hd' : ‖adj n b (dir n a)‖ = ‖root n - 1‖ := by
    rw [adj_norm,dir,norm_mul,crown_unit hn' norm_one ha,one_mul]
  have hm : z ∈ frame n u := subset_convexHull ℝ _ hz
  have hr (s : Bool) : Ray (frame n u) z (out n s z) := by
    refine ⟨hm,1,zero_lt_one,?_⟩
    rw [one_smul,out,add_sub_cancel]
    exact subset_convexHull ℝ _ (adj_mem hz hn' s)
  by_contra he
  obtain ⟨_,s,hs⟩ := tip_incident hn (Circle.norm_coe u) (frameBody (by omega) _) hd' he
  cases b
  · have hw : Wins false (frame n u) z (orient false (-dir n a)) := by
      rw [show orient false (-dir n a) = dir n a by simp [orient]]
      exact ⟨hm,hl,fun y hy h => by rw [hu y hy h]; simp⟩
    apply no_bend hn (neg_ne_zero.mpr hd) hw hr s
    simpa only [adj,neg_mul,neg_neg,or_comm] using hs
  · have hw : Wins true (frame n u) z (orient true (dir n a)) :=
      ⟨hm,hl,fun y hy h => by rw [hu y hy h]; simp⟩
    exact no_bend hn hd hw hr s hs

namespace Views

variable (V : Views D c w)

/-- Indices of all pieces presenting a full hull side to the given side. -/
def along (a : ℂ) : Finset (Fin k) :=
  Finset.univ.filter (V.OnSide a)

@[simp] theorem mem_along : i ∈ V.along a ↔ V.OnSide a i := by simp [along]

theorem side_tip (hn : 5 ≤ n) (ha : a ∈ crown n 1) (hi : V.OnSide a i)
    (x : ℝ) (b : Bool) :
    tip (block D c w i) ((line n a x-D.f i c)/(w:ℂ)) (adj n b (dir n a)) =
      profile n w V.tile (V.rev i) b (x-V.start a i) := by
  have he : (line n a x-D.f i c)/(w:ℂ) = line n a ((x-V.start a i)/w) := by
    have he := V.side_point hn ha hi ((x-V.start a i)/w)
    rw [mul_div_cancel₀ _ V.pos.ne',add_sub_cancel] at he
    rw [← he,add_sub_cancel_left,mul_div_cancel_left₀ _ (ofReal_ne_zero.mpr V.pos.ne')]
  rw [he,V.aligned hi.1,line_mul n a,adj_mul n a,
    tip_rotate (by omega : 0 < n) (hand_symmetric _ V.tile_symmetric) ha]
  rfl

theorem off_side_tip (hn : 5 ≤ n) (hs : Single D 1) (ha : a ∈ crown n 1)
    (hi : ¬V.OnSide a i) (x : ℝ) (b : Bool) :
    tip (block D c w i) ((line n a x-D.f i c)/(w:ℂ)) (adj n b (dir n a)) = 0 := by
  by_contra hne
  have hz := V.block_sub i (tip_mem (view_region V.pos (D.region i) (D.f i c)).closed hne)
  have he : height (dir n a) (D.f i c + (w:ℂ)*((line n a x-D.f i c)/(w:ℂ))) =
      height (dir n a) a := by
    rw [mul_div_cancel₀ _ (ofReal_ne_zero.mpr V.pos.ne'),add_sub_cancel]
    exact height_line ..
  obtain ⟨hv,hu⟩ := V.contact_unique hn ha hi hz he
  rw [tip_local (V.filled hs hv)] at hne
  exact hne (isolated_zero hn _ ha hv (V.contact_low hn ha hz he) hu b)

/-- The two signed records at the entire set of intercepts. -/
theorem single_side (hn : 5 ≤ n) (hs : Single D 1) (ha : a ∈ crown n 1)
    (b : Bool) (x : ℝ) :
    (∑ i ∈ V.along a, profile n w V.tile (V.rev i) b (x-V.start a i)) = ends b x := by
  have hd := adj_ne_zero (by omega : 0 < n) (dir_ne hn (crown_ne ha (by omega) one_ne_zero)) b
  rw [← outer hn ha,← sum_tips D V.sides V.pos c _ hd]
  rw [← Finset.sum_subset (Finset.subset_univ (V.along a))
    (fun i _ hi => V.off_side_tip hn hs ha (fun h => hi (V.mem_along.mpr h)) x b)]
  exact Finset.sum_congr rfl fun i hi => (V.side_tip hn ha (V.mem_along.mp hi) x b).symm

end Views
end Poly.Rotation
