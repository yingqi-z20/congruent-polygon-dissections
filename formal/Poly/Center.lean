module

public import Poly.Common
public import Poly.Touch
public import Poly.DiameterMotion

@[expose] public section

/-! Classification by the common image, vertex contact, and antipodal
chords. No arithmetic restriction on translations or cut coordinates. -/
noncomputable section
namespace Poly
open Set Hepta Complex Common
open scoped ComplexConjugate
variable {n k : ℕ}

theorem common_iff (hn : 3 ≤ n) (hk : 3 ≤ k) (d : ℂ) :
    (∃ (D : Dissection n k) (x : ℂ), ∀ i, D.f i x = d) ↔
      d = 0 ∧ k ∣ 2*n := by
  constructor
  · rintro ⟨D,x,h⟩
    exact D.common_center hn hk h
  · rintro ⟨rfl,h⟩
    exact (centered_iff hn).mpr h

theorem frame_norm_le (hn : 0 < n) {z : ℂ} (hz : z ∈ frame n 1) : ‖z‖ ≤ 1 := by
  have hc : crown n 1 ⊆ Metric.closedBall (0:ℂ) 1 := by
    intro x hx
    rw [Metric.mem_closedBall,dist_zero_right]
    exact (crown_unit hn norm_one hx).le
  simpa [Metric.mem_closedBall] using convexHull_min hc (convex_closedBall _ _) hz

/-- If some unit-circle points surround the origin, the unit disk that
contains them is unique. The proof uses a single supporting functional. -/
theorem unit_center {V : Set ℂ} {d : ℂ} (h₀ : (0:ℂ) ∈ convexHull ℝ V)
    (hv : ∀ z ∈ V, ‖z‖ = 1) (hd : ∀ z ∈ V, ‖z-d‖ ≤ 1) : d = 0 := by
  let f := reCLM.toLinearMap.comp (LinearMap.mulRight ℝ (conj d))
  have hsub : V ⊆ {z | normSq d / 2 ≤ f z} := by
    intro z hz
    change normSq d / 2 ≤ (z * conj d).re
    have h := pow_le_pow_left₀ (norm_nonneg _) (hd z hz) 2
    rw [Complex.sq_norm, normSq_sub, ← Complex.sq_norm z, hv z hz] at h
    linarith
  have h : normSq d / 2 ≤ f 0 := convexHull_min hsub (convex_halfSpace_ge f.isLinear _) h₀
  rw [map_zero] at h
  exact normSq_eq_zero.mp (le_antisymm (by linarith) (normSq_nonneg _))

/-- The hypothesis concerns just the contacts of one piece. In particular,
a part need not itself contain the centre. -/
theorem Dissection.center_of_contacts (D : Dissection n k) (hn : 0 < n)
    (i : Fin k) (hc : (0:ℂ) ∈ convexHull ℝ (D.part i ∩ crown n 1)) :
    ∀ j, D.f j ((D.f i).symm 0) = 0 := by
  intro j
  change D.rel i j 0 = 0
  have he : (D.rel i j).symm 0 = 0 := by
    apply unit_center hc (fun _ hz => crown_unit hn norm_one hz.2)
    intro z hz
    rw [← dist_eq_norm, ← (D.rel i j).dist_eq, IsometryEquiv.apply_symm_apply, dist_zero_right]
    exact frame_norm_le hn (D.sub j (D.rel_mem i j hz.1))
  exact ((D.rel i j).symm_apply_eq.mp he).symm

theorem surrounds_iff (hn : 3 ≤ n) :
    (∃ (D : Dissection n k) (i : Fin k), (0:ℂ) ∈ convexHull ℝ (D.part i ∩ crown n 1)) ↔
      k ∣ 2*n := by
  have hp : 0 < n := by omega
  constructor
  · rintro ⟨D,i,h⟩
    exact D.center_dvd hp (D.center_of_contacts hp i h)
  · intro h
    obtain ⟨D,_,hc⟩ := full_corners_of_dvd hn h
    obtain ⟨i,_⟩ := D.covered (sec_origin_mem hn)
    exact ⟨D,i,convexHull_mono (subset_inter (hc i) (Subset.refl _)) (sec_origin_mem hn)⟩

theorem all_vertices_iff (hn : 3 ≤ n) :
    (∃ (D : Dissection n k) (i : Fin k), crown n 1 ⊆ D.part i) ↔ k ∣ 2*n := by
  constructor
  · rintro ⟨D,i,hi⟩
    exact (surrounds_iff hn).mp
      ⟨D,i,convexHull_mono (subset_inter hi (Subset.refl _)) (sec_origin_mem hn)⟩
  · intro h
    obtain ⟨D,_,hc⟩ := full_corners_of_dvd hn h
    obtain ⟨i,_⟩ := D.covered (sec_origin_mem hn)
    exact ⟨D,i,hc i⟩

theorem even_chord (hn : 0 < n) (he : Even n) {x y : ℂ}
    (hx : x ∈ frame n 1) (hy : y ∈ frame n 1)
    (hd : dist x y = Metric.diam (frame n 1)) : x + y = 0 := by
  have h₁ : (1:ℂ) ∈ crown n 1 := rfl
  have h₂ : (-1:ℂ) ∈ crown n 1 := he.neg_one_pow.trans (one_pow n).symm
  have h := Metric.dist_le_diam_of_mem (frame_bounded hn)
    (subset_convexHull ℝ _ h₁) (subset_convexHull ℝ _ h₂)
  rw [← hd,dist_eq_norm,dist_eq_norm] at h
  have hs := pow_le_pow_left₀ (norm_nonneg _) h 2
  obtain ⟨ha,hb⟩ := diam_corners hn hx hy hd
  rw [Complex.sq_norm,Complex.sq_norm,normSq_sub,normSq_sub,
    ← Complex.sq_norm x,← Complex.sq_norm y,crown_unit hn norm_one ha,
    crown_unit hn norm_one hb] at hs
  apply normSq_eq_zero.mp
  apply le_antisymm _ (normSq_nonneg _)
  rw [normSq_add,← Complex.sq_norm x,← Complex.sq_norm y,
    crown_unit hn norm_one ha,crown_unit hn norm_one hb]
  norm_num at hs ⊢
  linarith

/-- For an even polygon every longest chord passes through its centre. -/
theorem even_diameter_iff (hn : 3 ≤ n) (he : Even n) :
    (∃ D : Dissection n k, Metric.diam D.P = Metric.diam (frame n 1)) ↔ k ∣ 2*n := by
  refine ⟨?_,diameter_of_dvd hn⟩
  rintro ⟨D,hd⟩
  obtain ⟨i,_⟩ := D.covered (sec_origin_mem hn)
  have hp : 0 < n := by omega
  obtain ⟨x,hx,y,hy,hxy⟩ := D.part_diam_pair hp i
  rw [hd] at hxy
  have h := even_chord hp he (D.sub i hx) (D.sub i hy) hxy
  obtain ⟨ha,hb⟩ := diam_corners hp (D.sub i hx) (D.sub i hy) hxy
  apply (surrounds_iff hn).mp
  refine ⟨D,i,?_⟩
  have hu := subset_convexHull ℝ (D.part i ∩ crown n 1)
  have hm := (convex_convexHull ℝ _)
    (hu (show x ∈ D.part i ∩ crown n 1 from ⟨hx,ha⟩))
    (hu (show y ∈ D.part i ∩ crown n 1 from ⟨hy,hb⟩))
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  rwa [← smul_add,h,smul_zero] at hm

end Poly
