module

public import Poly.HalfOddGeometry

@[expose] public section

/-! Triangulation of the closed upper half, followed by cancellation of
all internal radial endpoint terms. -/
noncomputable section
namespace Poly.HalfOdd
open Set Hepta Complex TriGrid
variable {m : ℕ}

def mid (m : ℕ) : Fin (2*m+1) := ⟨m,by omega⟩

def cap (m : ℕ) : Set ℂ := tri 0 (vertex m m) (foot m)

def index : Option (Fin m) → Fin (2*m+1)
  | none => mid m
  | some j => ⟨j.val,by omega⟩

def part : Option (Fin m) → Set ℂ
  | none => cap m
  | some j => sec (2*m+1) (index (some j))

private theorem mid_im (hm : 0 < m) (p : ℝ × ℝ) :
    (secEquiv (by omega : 3 ≤ 2*m+1) (mid m) p).im = (p.1 - p.2) * rise m := by
  rw [secEquiv_apply_smul]
  change (p.1 • vertex m m + p.2 • vertex m (m+1)).im = _
  rw [vertex_middle_conj,add_im,smul_im,smul_im,conj_im]
  simp only [rise,smul_eq_mul]
  ring

theorem cap_eq (hm : 0 < m) :
    cap m = sec (2*m+1) (mid m) ∩ {z : ℂ | 0 ≤ z.im} := by
  have hn : 3 ≤ 2*m+1 := by omega
  apply Subset.antisymm
  · apply convexHull_min _
      ((sector_cell hn (mid m)).body.convex.inter (convex_halfSpace_ge imLm.isLinear 0))
    have h₀ : 0 ∈ sec (2*m+1) (mid m) := subset_convexHull ℝ _ (by simp)
    have hx : vertex m m ∈ sec (2*m+1) (mid m) :=
      subset_convexHull ℝ _ (by simp [mid,vertex])
    have hy : vertex m (m+1) ∈ sec (2*m+1) (mid m) :=
      subset_convexHull ℝ _ (by simp [mid,vertex])
    have hf : foot m ∈ sec (2*m+1) (mid m) := by
      rw [← foot_mid]
      exact (sector_cell hn (mid m)).body.convex hx hy (by norm_num) (by norm_num) (by norm_num)
    simp [insert_subset_iff,h₀,hx,hf,vertex_top (m := m) le_rfl]
  · rintro z ⟨hz,hz'⟩
    rw [← sec_image hn] at hz
    obtain ⟨p,⟨hx,hy,hs⟩,rfl⟩ := hz
    change 0 ≤ (secEquiv hn (mid m) p).im at hz'
    rw [mid_im hm] at hz'
    have hh := nonneg_of_mul_nonneg_left hz' (rise_pos hm)
    have h := (convex_convexHull ℝ ({0,vertex m m,foot m} : Set ℂ)).sum_mem
      (t := Finset.univ) (w := ![1-p.1-p.2,p.1-p.2,2*p.2]) (z := ![0,vertex m m,foot m])
      (by intro i _; fin_cases i <;> simp <;> linarith)
      (by rw [Fin.sum_univ_three]; change 1-p.1-p.2 + (p.1-p.2) + 2*p.2 = 1; ring)
      (by intro i _; apply subset_convexHull; fin_cases i <;> simp)
    rw [Fin.sum_univ_three] at h
    change (1-p.1-p.2) • (0:ℂ) + (p.1-p.2) • vertex m m + (2*p.2) • foot m ∈ cap m at h
    rw [secEquiv_apply_smul]
    change p.1 • vertex m m + p.2 • vertex m (m+1) ∈ cap m
    convert h using 1
    rw [← foot_mid]
    simp only [real_smul,ofReal_mul,ofReal_sub,ofReal_div,ofReal_one,ofReal_ofNat]
    ring

theorem cap_cell (hm : 0 < m) : Cell (cap m) := by
  apply triangle_cell
  rw [show tri 0 (vertex m m) (foot m) = _ from cap_eq hm,interior_inter]
  let i := mid m
  have hn : 3 ≤ 2*m+1 := by omega
  refine ⟨secEquiv hn i (1/2,1/4), (secEquiv_mem_interior_sec ..).mpr (by norm_num),?_⟩
  have ho : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const continuous_im
  refine interior_maximal (fun (z : ℂ) hz => (show (0:ℝ) < z.im from hz).le) ho ?_
  change 0 < (secEquiv hn (mid m) ((1/2:ℝ),(1/4:ℝ))).im
  rw [mid_im hm]
  exact mul_pos (by norm_num) (rise_pos hm)

theorem part_cell (hm : 0 < m) (i : Option (Fin m)) : Cell (part i) := by
  cases i
  · exact cap_cell hm
  · exact sector_cell (by omega) _

theorem upper_tiling (hm : 0 < m) : Tiling (upper (2*m+1)) (@part m) := by
  have hn : 3 ≤ 2*m+1 := by omega
  have hs (i : Option (Fin m)) : part i ⊆ sec (2*m+1) (index i) := by
    cases i
    · rw [part,cap_eq hm]; exact inter_subset_left
    · exact Subset.rfl
  constructor
  · apply Subset.antisymm
    · apply iUnion_subset
      intro i
      refine subset_inter ((hs i).trans (sec_sub_frame hn _)) ?_
      cases i with
      | none => rw [part,cap_eq hm]; exact inter_subset_right
      | some j =>
        have h₁ := vertex_top (m := m) j.isLt.le
        have h₂ := vertex_top (m := m) j.isLt
        apply convexHull_min _ (convex_halfSpace_ge imLm.isLinear 0)
        change ({0,vertex m j.val,vertex m (j.val+1)} : Set ℂ) ⊆ {z | 0 ≤ z.im}
        simp [insert_subset_iff,h₁,h₂]
    · rintro z ⟨hz,hz'⟩
      rw [← sector_cover hn] at hz
      obtain ⟨i,hi⟩ := mem_iUnion.mp hz
      rcases lt_trichotomy i.val m with h|h|h
      · exact mem_iUnion.mpr ⟨some ⟨i.val,h⟩,hi⟩
      · have he : i = mid m := Fin.ext h
        subst i
        refine mem_iUnion.mpr ⟨none,?_⟩
        rw [part,cap_eq hm]
        exact ⟨hi,hz'⟩
      · rw [← sec_image hn] at hi
        obtain ⟨p,⟨hx,hy,ht⟩,rfl⟩ := hi
        rw [secEquiv_apply_smul] at hz' ⊢
        change 0 ≤ (p.1 • vertex m i.val + p.2 • vertex m (i.val+1)).im at hz'
        simp only [add_im,smul_im,smul_eq_mul] at hz'
        refine mem_iUnion.mpr ⟨some ⟨0,hm⟩,?_⟩
        change p.1 • vertex m i.val + p.2 • vertex m (i.val+1) ∈ sec (2*m+1) ⟨0,by omega⟩
        have h₁ := vertex_lower h i.isLt
        by_cases hlast : i.val+1 = 2*m+1
        · have he : vertex m (i.val+1) = 1 := by
            rw [vertex,hlast,(root_primitive (by omega : 0 < 2*m+1)).pow_eq_one]
          rw [he,one_im,mul_zero,add_zero] at hz'
          have he' : p.1 = 0 := by nlinarith
          rw [he,he',zero_smul,zero_add,← sec_image hn]
          refine ⟨(p.2,0),⟨hy,le_rfl,by simp; linarith⟩,?_⟩
          simp
        · have h₂ := vertex_lower (show m < i.val+1 by omega) (by omega)
          have he : p.1 = 0 := by nlinarith
          have he' : p.2 = 0 := by nlinarith
          rw [he,he',zero_smul,zero_smul,zero_add]
          exact subset_convexHull ℝ _ (by simp)
  · intro i j h
    have he : index i ≠ index j := by
      intro e
      have hc := congrArg Fin.val e
      cases i <;> cases j <;> simp [index,mid] at hc h <;> omega
    exact (sector_apart hn he).mono (interior_mono (hs i)) (interior_mono (hs j))

theorem upper_region (hm : 0 < m) : Region (upper (2*m+1)) := by
  rw [← (upper_tiling hm).cover]
  exact region_iUnion fun i => region_cell (part_cell hm i)

end Poly.HalfOdd
