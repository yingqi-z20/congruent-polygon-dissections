module

public import Poly.HexPlaneTile
public import Poly.Sector
public import Hepta.Additive

@[expose] public section

/-! Directed unit edges and positive equilateral triangles. The only
possible nonzero endpoint jumps are at their three edge ends. -/

noncomputable section
namespace Poly.HexRigid
open Hepta Set Complex HexPlane
open scoped ComplexConjugate

abbrev ω : ℂ := root 6

theorem omega_six : ω^6 = 1 := (root_primitive (by decide : 0 < 6)).pow_eq_one

theorem omega_norm : ‖ω‖ = 1 := cis_norm _

theorem omega_ne : ω ≠ 0 := sec_root_ne _

theorem omega_sq : ω^2 = ω - 1 := by
  have h : E (-1,1) = ω^2 := corners_eq 2
  have h1 : E (1,0) = 1 := by simpa [corners] using corners_eq 0
  have hw : E (0,1) = ω := by simpa [corners] using corners_eq 1
  rw [← h, ← hw, ← h1, ← map_sub]
  congr 1
  ext <;> norm_num

theorem omega_cube : ω^3 = -1 := by
  rw [pow_succ, omega_sq, sub_mul, ← sq, omega_sq]
  ring

theorem conj_omega : conj ω = 1 - ω := by
  apply mul_left_cancel₀ omega_ne
  rw [mul_conj, ← Complex.sq_norm, omega_norm, mul_sub, ← sq, omega_sq]
  norm_num

/-- A pair `(a,d)` denotes the oriented edge from `a` to `a+d`. -/
abbrev Edge := ℂ × ℂ

def stepEdge (e : Edge) : Edge := (e.1+e.2, ω^2 * e.2)

def around (e : Edge) : Set Edge := {e, stepEdge e, stepEdge (stepEdge e)}

def verts (e : Edge) : Set ℂ := {e.1, (stepEdge e).1, (stepEdge (stepEdge e)).1}

def tri (e : Edge) : Set ℂ := convexHull ℝ (verts e)

theorem step_two (e : Edge) : stepEdge (stepEdge e) = (e.1+ω*e.2,-ω*e.2) := by
  apply Prod.ext
  · simp only [stepEdge, omega_sq]
    ring
  · dsimp only [stepEdge]
    rw [← mul_assoc, ← pow_add, show 2+2 = 3+1 by rfl, pow_succ, omega_cube, neg_one_mul]

theorem step_three (e : Edge) : stepEdge (stepEdge (stepEdge e)) = e := by
  rw [step_two e]
  apply Prod.ext
  · simp [stepEdge]
  · dsimp only [stepEdge]
    rw [← mul_assoc, mul_neg, ← pow_succ, omega_cube, neg_neg, one_mul]

theorem step_norm (e : Edge) : ‖(stepEdge e).2‖ = ‖e.2‖ := by
  simp [stepEdge, omega_norm]

theorem tri_eq (e : Edge) : tri e = convexHull ℝ {e.1, e.1+e.2, e.1+ω*e.2} := by
  rw [tri, verts, step_two]
  rfl

theorem tri_step (e : Edge) : tri (stepEdge e) = tri e := by
  unfold tri verts
  rw [step_three]
  congr 1
  ext z
  simp only [mem_insert_iff, mem_singleton_iff]
  tauto

theorem tri_around {e f : Edge} (h : f ∈ around e) : tri f = tri e := by
  rcases h with rfl|h
  · rfl
  rcases h with rfl|h
  · exact tri_step e
  rw [mem_singleton_iff] at h
  rw [h, tri_step, tri_step]

theorem norm_around {e f : Edge} (h : f ∈ around e) : ‖f.2‖ = ‖e.2‖ := by
  simp only [around, mem_insert_iff, mem_singleton_iff] at h
  rcases h with rfl|rfl|rfl <;> simp [step_norm]

theorem step_around {e f : Edge} (h : f ∈ around e) : stepEdge f ∈ around e := by
  simp only [around, mem_insert_iff, mem_singleton_iff] at h ⊢
  rcases h with rfl|rfl|rfl <;> simp [step_three]

theorem tri_cell {e : Edge} (h : ‖e.2‖ = 1) : Cell (tri e) := by
  let x : Circle := ⟨e.2, by change e.2 ∈ Metric.sphere (0:ℂ) 1; simpa [Metric.mem_sphere]⟩
  let g := (rotation x).toIsometryEquiv.trans (IsometryEquiv.addLeft e.1)
  have he : g '' sec 6 0 = tri e := by
    rw [sec, iso_hull, tri_eq]
    have hg (z : ℂ) : g z = e.1 + e.2*z := rfl
    simp [hg, ω, mul_comm]
  refine ⟨⟨_,(finite_singleton _).insert _ |>.insert _, tri_eq e⟩, ?_⟩
  rw [← he, ← iso_int]
  exact (sector_cell (by decide : 3 ≤ 6) 0).thick.image _

variable {e : Edge} {v z : ℂ}

private theorem height_third (hd : e.2 ≠ 0) :
    height e.2 e.1 < height e.2 (stepEdge (stepEdge e)).1 := by
  rw [step_two]
  dsimp only
  rw [map_add, lt_add_iff_pos_right]
  change 0 < (ω * e.2 / e.2).im
  rw [mul_div_cancel_right₀ _ hd]
  exact sec_root_im_pos (by decide)

private theorem height_second (e : Edge) :
    height e.2 (stepEdge e).1 = height e.2 e.1 := by
  rw [stepEdge, map_add, height_self, add_zero]

/-- At a supporting side, the two contributions come from its endpoints. -/
theorem edge_tip (hu : ‖e.2‖ = 1) (z : ℂ) :
    tip (tri e) z e.2 = bit (z = e.1+e.2) - bit (z = e.1) := by
  have hd := norm_ne_zero_iff.mp (hu.trans_ne one_ne_zero)
  have h₁ := height_second e
  have h₂ := height_third hd
  have hv : ∀ w ∈ verts e, height e.2 e.1 ≤ height e.2 w := by
    simp only [verts, mem_insert_iff, mem_singleton_iff]
    rintro _ (rfl|rfl|rfl)
    · exact le_rfl
    · exact h₁.ge
    · exact h₂.le
  have hl : Low (tri e) e.1 e.2 :=
    fun _ hw => convexHull_min (show verts e ⊆ {w | height e.2 e.1 ≤ height e.2 w}
      from fun w hw => hv w hw) (convex_halfSpace_ge (height e.2).isLinear _) hw
  have hs (w : ℂ) (hw : w ∈ tri e) (he : height e.2 w = height e.2 e.1) :
      w ∈ segment ℝ e.1 (e.1+e.2) := by
    rw [← convexHull_pair]
    refine convexHull_mono ?_ (cut_hull hv hw he)
    rintro x ⟨hx,hx'⟩
    simp only [verts, mem_insert_iff, mem_singleton_iff] at hx
    rcases hx with rfl|rfl|rfl
    · exact mem_insert _ _
    · exact mem_insert_of_mem _ rfl
    · exact (h₂.ne' hx').elim
  have hu' : bottom (tri e) z (-e.2) = 0 := by
    by_contra h
    have hf := bottom_face (neg_ne_zero.mpr hd) h
    have hm := hf.low _ (subset_convexHull ℝ (verts e) (by
      exact mem_insert_of_mem _ (mem_insert_of_mem _ rfl) :
      (stepEdge (stepEdge e)).1 ∈ verts e))
    have unique (w : ℂ) (hw : w ∈ verts e) (he : height (-e.2) w = height (-e.2) z) :
        w = (stepEdge (stepEdge e)).1 := by
      rw [height_neg, height_neg] at hm he
      simp only [verts, mem_insert_iff, mem_singleton_iff] at hw
      rcases hw with rfl|rfl|rfl <;> first | rfl | linarith
    obtain ⟨x,hx,y,hy,hne,he,hf'⟩ := hf.vertices
    exact hne ((unique x hx he).trans (unique y hy hf').symm)
  rw [tip_body (tri_cell hu).body z hd, hu', add_zero]
  exact bottom_segment hd (subset_convexHull ℝ (verts e) (mem_insert _ _)) hl
    (subset_convexHull ℝ (verts e) (mem_insert_of_mem _ (mem_insert _ _))) hs z

private theorem pair_edge {x y : ℂ} (hx : x ∈ verts e) (hy : y ∈ verts e)
    (hne : x ≠ y) (he : height v x = height v y) :
    ∃ f ∈ around e, height v (stepEdge f).1 = height v f.1 := by
  simp only [verts, mem_insert_iff, mem_singleton_iff] at hx hy
  rcases hx with rfl|rfl|rfl <;> rcases hy with rfl|rfl|rfl
  · contradiction
  · exact ⟨e, mem_insert .., he.symm⟩
  · exact ⟨stepEdge (stepEdge e), by simp [around], by rw [step_three]; exact he⟩
  · exact ⟨e, mem_insert .., he⟩
  · contradiction
  · exact ⟨stepEdge e, by simp [around], he.symm⟩
  · exact ⟨stepEdge (stepEdge e), by simp [around], by rw [step_three]; exact he.symm⟩
  · exact ⟨stepEdge e, by simp [around], he⟩
  · contradiction

private theorem parallel_unit {u : ℂ} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (h : height v u = 0) : u = v ∨ u = -v := by
  have h₀ := norm_ne_zero_iff.mp (hv.trans_ne one_ne_zero)
  obtain ⟨a,ha⟩ := (height_eq h₀ (x := 0) (y := u)).mp (by rw [h, map_zero])
  rw [zero_add] at ha
  rw [ha, norm_smul, hv, mul_one, Real.norm_eq_abs] at hu
  rcases le_total 0 a with h | h
  · rw [abs_of_nonneg h] at hu
    exact .inl (by rw [ha, hu, one_smul])
  · rw [abs_of_nonpos h] at hu
    have : a = -1 := by linarith
    exact .inr (by rw [ha, this, neg_one_smul])

/-- A nonzero jump selects one of the three directed edges. Its direction
is specified up to sign, and the value is the signed endpoint count. -/
theorem tip_resolve (hu : ‖e.2‖ = 1) (hv : ‖v‖ = 1) (ht : tip (tri e) z v ≠ 0) :
    ∃ f ∈ around e, (f.2 = v ∨ f.2 = -v) ∧
      ∀ p, tip (tri e) p v = bit (p = f.1 + f.2) - bit (p = f.1) := by
  have hd := norm_ne_zero_iff.mp (hv.trans_ne one_ne_zero)
  have hv' : ∃ x ∈ verts e, ∃ y ∈ verts e, x ≠ y ∧ height v x = height v y := by
    rw [tip_body (tri_cell hu).body _ hd] at ht
    by_cases h : bottom (tri e) z v = 0
    · rw [h,zero_add] at ht
      obtain ⟨x,hx,y,hy,hm,ha,hb⟩ := (bottom_face (neg_ne_zero.mpr hd) ht).vertices
      exact ⟨x,hx,y,hy,hm, by simpa only [height_neg, neg_inj] using ha.trans hb.symm⟩
    obtain ⟨x,hx,y,hy,hm,ha,hb⟩ := (bottom_face hd h).vertices
    exact ⟨x,hx,y,hy,hm,ha.trans hb.symm⟩
  obtain ⟨x,hx,y,hy,hm,hxy⟩ := hv'
  obtain ⟨f,hf,he⟩ := pair_edge hx hy hm hxy
  have hf' := (norm_around hf).trans hu
  change height v (f.1+f.2) = height v f.1 at he
  rw [map_add, add_eq_left] at he
  have hpar := parallel_unit hf' hv he
  refine ⟨f,hf,hpar,fun p => ?_⟩
  rw [← tri_around hf, ← edge_tip hf' p]
  rcases hpar with h | h
  · rw [h]
  · rw [h]
    simp only [tip, neg_neg, add_comm]

end Poly.HexRigid
