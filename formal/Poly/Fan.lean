module

public import Poly.Sector
public import Poly.Tiling

@[expose] public section

/-! Subdivide a fundamental triangle into arbitrarily many triangles,
all touching its distinguished vertex. In coordinates on the sector,
the base is the segment from (0,0) to (1/2,1/2). -/
noncomputable section
namespace Poly.Fan
open Set Hepta

def half : Set (ℝ × ℝ) :=
  {p | 0 ≤ p.2 ∧ p.2 ≤ p.1 ∧ p.1 + p.2 ≤ 1}

def slice (a b : ℝ) : Set (ℝ × ℝ) :=
  {p | 0 ≤ p.1 - p.2 ∧ p.1 - p.2 ≤ 1 ∧
    a * (1 - (p.1 - p.2)) ≤ p.2 ∧ p.2 ≤ b * (1 - (p.1 - p.2))}

theorem slice_convex (a b : ℝ) : Convex ℝ (slice a b) := by
  rintro p ⟨h₁,h₂,h₃,h₄⟩ q ⟨g₁,g₂,g₃,g₄⟩ u v hu hv huv
  simp only [slice, mem_ofPred_eq, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
    Prod.smul_snd, smul_eq_mul]
  refine ⟨?_,?_,?_,?_⟩
  · linarith only [mul_nonneg hu h₁, mul_nonneg hv g₁]
  · linarith only [huv, mul_le_mul_of_nonneg_left h₂ hu, mul_le_mul_of_nonneg_left g₂ hv]
  · linarith only [congrArg (a * ·) huv, mul_le_mul_of_nonneg_left h₃ hu,
      mul_le_mul_of_nonneg_left g₃ hv]
  · linarith only [congrArg (b * ·) huv, mul_le_mul_of_nonneg_left h₄ hu,
      mul_le_mul_of_nonneg_left g₄ hv]

theorem slice_hull {a b : ℝ} (hab : a < b) :
    slice a b = convexHull ℝ {(1,0), (a,a), (b,b)} := by
  apply Subset.antisymm
  · rintro ⟨x,y⟩ ⟨hx,hy,hl,hr⟩
    dsimp only at hx hy hl hr
    let t := x-y
    let v := (y - a*(1-t)) / (b-a)
    have hv : 0 ≤ v := div_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hab.le)
    have he : v * (b-a) = y - a*(1-t) := div_mul_cancel₀ _ (sub_ne_zero.mpr hab.ne')
    have hu : 0 ≤ 1-t-v := by
      apply nonneg_of_mul_nonneg_right _ (sub_pos.mpr hab)
      change y ≤ b*(1-t) at hr
      linarith only [hr,he]
    have h := (convex_convexHull ℝ ({(1,0),(a,a),(b,b)} : Set (ℝ × ℝ))).sum_mem
      (t := Finset.univ) (w := ![t,1-t-v,v]) (z := ![(1,0),(a,a),(b,b)])
      (by intro i _; fin_cases i <;> first | exact hx | exact hu | exact hv)
      (by simp [Fin.sum_univ_three]; ring)
      (by intro i _; apply subset_convexHull; fin_cases i <;> simp)
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk] at h
    convert h using 1
    ext <;> dsimp [t] at he ⊢ <;> linarith
  · refine convexHull_min ?_ (slice_convex a b)
    intro p hp
    simp only [mem_insert_iff, mem_singleton_iff] at hp
    rcases hp with rfl | rfl | rfl <;> simp [slice, hab.le]

theorem slice_thick {a b : ℝ} (hab : a < b) : (interior (slice a b)).Nonempty := by
  let O : Set (ℝ × ℝ) := {p | 0 < p.1-p.2 ∧ p.1-p.2 < 1 ∧
    a*(1-(p.1-p.2)) < p.2 ∧ p.2 < b*(1-(p.1-p.2))}
  have ho : IsOpen O := by
    simp only [O, ofPred_and]
    repeat' first | apply IsOpen.inter | apply isOpen_lt
    all_goals fun_prop
  have sub : O ⊆ slice a b := fun _ h => ⟨h.1.le,h.2.1.le,h.2.2.1.le,h.2.2.2.le⟩
  refine ⟨(1/2+(a+b)/4,(a+b)/4), interior_maximal sub ho ?_⟩
  simp only [O, mem_ofPred_eq]
  constructor <;> [linarith; refine ⟨by linarith,by linarith,by linarith⟩]

theorem slice_strict {a b : ℝ} {p : ℝ × ℝ} (h : p ∈ interior (slice a b)) :
    p.2 < b*(1-(p.1-p.2)) := by
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h)
  have hh : (p.1+ε/2,p.2+ε/2) ∈ slice a b := hball (by
    rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    simp only [max_lt_iff, abs_lt]
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩)
  have := hh.2.2.2
  dsimp only at this
  linarith

variable {m n : ℕ}

def blade (i : Fin m) := slice (i.val/(2*(m:ℝ))) ((i.val+1)/(2*(m:ℝ)))

theorem blade_width (i : Fin m) : i.val/(2*(m:ℝ)) < (i.val+1)/(2*(m:ℝ)) := by
  have hm : 0 < m := Nat.zero_lt_of_lt i.isLt
  exact div_lt_div_of_pos_right (by linarith) (by positivity)

theorem blade_tip (i : Fin m) : ((1,0) : ℝ × ℝ) ∈ blade i := by simp [blade,slice]

theorem blade_apart : Pairwise fun i j : Fin m =>
    Disjoint (interior (blade i)) (interior (blade j)) := by
  have aux (i j : Fin m) (h : i < j) : Disjoint (interior (blade i)) (interior (blade j)) := by
    refine disjoint_left.mpr fun p hi hj => ?_
    have hl := slice_strict hi
    have hr := (interior_subset hj).2.2.1
    have hij : (i.val:ℝ)+1 ≤ j.val := by exact_mod_cast (show i.val+1 ≤ j.val from h)
    exact hl.not_ge ((mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right hij (by positivity : (0:ℝ) ≤ 2*m))
      (sub_nonneg.mpr (interior_subset hj).2.1)).trans hr)
  intro i j h
  exact (lt_or_gt_of_ne h).elim (aux i j) fun hj => (aux j i hj).symm

/-- This includes the apex, where the width of all intervals is zero. -/
private theorem interval {t u : ℝ} (ht : 0 ≤ t) (hm : 0 < m)
    (he : t ≤ m*u) : ∃ i : Fin m, (i.val:ℝ)*u ≤ t ∧ t ≤ (i.val+1 : ℝ)*u := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases h : (m:ℝ)*u ≤ t
    · exact ⟨⟨m, by omega⟩, h, by simpa using he⟩
    have hm' : 0 < m := by
      by_contra! h0
      exact h (by simp [Nat.eq_zero_of_le_zero h0,ht])
    obtain ⟨i,hi,hi'⟩ := ih hm' (le_of_not_ge h)
    exact ⟨i.castSucc,hi,hi'⟩

theorem blade_cover (hm : 0 < m) : (⋃ i : Fin m, blade i) = half := by
  have hm' : 0 < (m:ℝ) := by exact_mod_cast hm
  ext p
  rw [mem_iUnion]
  constructor
  · rintro ⟨i,hlo,hhi,hl,hr⟩
    have h₀ := sub_nonneg.mpr hhi
    have h₁ : ((i.val:ℝ)+1)/(2*m) ≤ 1/2 := by
      rw [div_le_iff₀ (by positivity)]
      have : (i.val:ℝ)+1 ≤ m := by exact_mod_cast i.isLt
      linarith
    have hb := hr.trans (mul_le_mul_of_nonneg_right h₁ h₀)
    exact ⟨(mul_nonneg (by positivity) h₀).trans hl, sub_nonneg.mp hlo, by linarith⟩
  · rintro ⟨hy,hd,hs⟩
    have hi : 2 * (m:ℝ) * p.2 ≤ m*(1 - (p.1-p.2)) := by
      linarith only [mul_le_mul_of_nonneg_left hs hm'.le]
    obtain ⟨i,h₁,h₂⟩ := interval (by positivity) hm hi
    refine ⟨i,sub_nonneg.mpr hd,by linarith,?_,?_⟩
    · rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity),mul_comm p.2]
      exact h₁
    · rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity),mul_comm p.2]
      exact h₂


theorem half_slice : half = slice 0 (1/2) := by
  ext p
  simp only [half, slice, mem_ofPred_eq, zero_mul]
  constructor
  · rintro ⟨h,g,f⟩
    exact ⟨by linarith, by linarith, h, by linarith⟩
  · rintro ⟨h,_,g,f⟩
    exact ⟨g, by linarith, by linarith⟩

theorem slice_cell (e : (ℝ × ℝ) ≃L[ℝ] ℂ) {a b : ℝ} (hab : a < b) :
    Cell (e '' slice a b) := by
  refine ⟨⟨e '' {(1,0), (a,a), (b,b)}, ?_, ?_⟩, ?_⟩
  · exact (((finite_singleton _).insert _).insert _).image _
  · rw [slice_hull hab]
    exact e.toLinearMap.image_convexHull _
  · change (interior (e.toHomeomorph '' _)).Nonempty
    rw [← Homeomorph.image_interior]
    exact (slice_thick hab).image _

theorem blade_tiling (e : (ℝ × ℝ) ≃L[ℝ] ℂ) (hm : 0 < m) :
    Tiling (e '' half) (fun i : Fin m => e '' blade i) := by
  constructor
  · rw [← image_iUnion, blade_cover hm]
  · intro i j h
    change Disjoint (interior (e.toHomeomorph '' blade i)) (interior (e.toHomeomorph '' blade j))
    rw [← Homeomorph.image_interior, ← Homeomorph.image_interior,
      disjoint_image_iff e.toHomeomorph.injective]
    exact blade_apart h

end Poly.Fan
