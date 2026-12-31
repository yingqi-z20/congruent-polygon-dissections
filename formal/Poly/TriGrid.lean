module

public import Poly.TriGridBisect

@[expose] public section

/-! The constructive direction of the fixed-axis theorem in
`triangle_more/result/axes.md`, and refinements of all regular sectors. -/

noncomputable section
namespace Poly
open Set Hepta Complex
open scoped ComplexConjugate

namespace TriGrid
variable {u : ℂ}

theorem frame_three (hu : u ∈ crown 3 1) :
    frame 3 1 = tri u (u * root 3) (u * root 3 ^ 2) := by
  have hn : 0 < (3:ℕ) := by decide
  have hr : root 3 ∈ crown 3 1 := (root_primitive hn).pow_eq_one.trans (one_pow _).symm
  unfold frame tri
  congr 1
  ext z
  simp only [mem_insert_iff,mem_singleton_iff]
  constructor
  · intro hz
    obtain ⟨k,hk,he⟩ := (root_primitive hn).eq_pow_of_pow_eq_one
      (show (z/u)^3 = 1 from (show (z/u)^3 = 1^3 from crown_div one_ne_zero hz hu).trans
        (one_pow _))
    have h : z = u * root 3 ^ k := by
      rw [he,mul_div_cancel₀ _ (crown_ne hu hn one_ne_zero)]
    interval_cases k <;> simp [h]
  · rintro (rfl|rfl|rfl)
    · exact hu
    · exact crown_mul hu hr
    · exact crown_mul hu ((root_pow_n hn 2).trans (one_pow _).symm)

theorem frame_interior {n : ℕ} (hn : 3 ≤ n) : (interior (frame n 1)).Nonempty := by
  let i : Fin n := ⟨0,by omega⟩
  exact (sector_cell hn i).thick.mono (interior_mono (sec_sub_frame hn i))

theorem median_symmetry (hu : u ∈ crown 3 1) :
    ∃ g : Iso, (∀ z, g z = u^2 * conj z + g 0) ∧ g u = u ∧
      g (u * root 3) = u * root 3 ^ 2 ∧ g (u * root 3 ^ 2) = u * root 3 := by
  have hn : 0 < (3:ℕ) := by decide
  have hnorm : ‖u‖ = 1 := crown_unit hn norm_one hu
  let v : Circle := ⟨u^2, by
    change u^2 ∈ Metric.sphere (0:ℂ) 1
    rw [Metric.mem_sphere,dist_zero_right,norm_pow,hnorm,one_pow]⟩
  let g := conjLIE.toIsometryEquiv.trans (rotation v).toIsometryEquiv
  have hg (z : ℂ) : g z = u^2 * conj z := rfl
  have hfix : u^2 * conj u = u := by
    rw [pow_two,mul_assoc,mul_conj,← Complex.sq_norm,hnorm,one_pow,ofReal_one,mul_one]
  have hi : conj (root 3) = root 3 ^ 2 := by
    rw [← inv_eq_conj (show ‖root 3‖ = 1 from cis_norm _)]
    exact inv_eq_of_mul_eq_one_left (by rw [← pow_succ]; exact (root_primitive hn).pow_eq_one)
  have hj : conj (root 3 ^ 2) = root 3 := by rw [← hi,conj_conj]
  refine ⟨g,fun z => by simp only [hg,map_zero,mul_zero,add_zero],hfix,?_,?_⟩
  · rw [hg,map_mul,← mul_assoc,hfix,hi]
  · rw [hg,map_mul,← mul_assoc,hfix,hj]

theorem double_frame {h : ℕ} (hh : 0 < h) (hu : u ∈ crown 3 1) :
    ∃ D : Dissection 3 (2*h^2),
      D.P = shrink h (tri u (u * root 3) (midpoint ℝ (u * root 3) (u * root 3 ^ 2))) ∧
      ∀ i, Axes u (D.f i) := by
  have ht := frame_interior (n := 3) le_rfl
  rw [frame_three hu] at ht
  obtain ⟨g,hg,ha,hb,hc⟩ := median_symmetry hu
  obtain ⟨hp,f,hf,htile⟩ := tile_isosceles ht g hg ha hb hc hh
  rw [← frame_three hu] at htile
  exact ⟨⟨_,f,region_cell hp,hp.thick,htile.cover,htile.apart⟩,rfl,hf⟩

end TriGrid
open TriGrid

theorem triangle_square_parallel {h : ℕ} (hh : 0 < h) :
    ∃ D : Dissection 3 (h^2), D.P = shrink h (frame 3 1) ∧ ∀ i, Parallel (D.f i) := by
  have hu : (1:ℂ) ∈ crown 3 1 := rfl
  have ht := frame_interior (n := 3) le_rfl
  rw [frame_three hu] at ht
  obtain ⟨f,hf,htile⟩ := tile_triangle ht hh
  have hp := shrink_cell (triangle_cell ht) hh
  rw [← frame_three hu] at hp htile
  exact ⟨⟨_,f,region_cell hp,hp.thick,htile.cover,htile.apart⟩,rfl,hf⟩

/-- Either family works for *any* prescribed median (the line through
the origin and the vertex u) and its perpendicular. -/
theorem triangle_axes_sufficient {u : ℂ} (hu : u ∈ crown 3 1) {k : ℕ}
    (hk : ∃ h : ℕ, 0 < h ∧ (k = h^2 ∨ k = 2*h^2)) :
    ∃ D : Dissection 3 k, ∀ i, Axes u (D.f i) := by
  obtain ⟨h,hh,rfl|rfl⟩ := hk
  · obtain ⟨D,_,hD⟩ := triangle_square_parallel hh
    exact ⟨D, fun i => Or.inl (hD i)⟩
  · obtain ⟨D,_,hD⟩ := double_frame hh hu
    exact ⟨D,hD⟩

theorem triangle_square {h : ℕ} (hh : 0 < h) : Splits 3 (h^2) :=
  ⟨(triangle_square_parallel hh).choose⟩

theorem triangle_twice_square {h : ℕ} (hh : 0 < h) : Splits 3 (2*h^2) :=
  ⟨(double_frame hh (show (1:ℂ) ∈ crown 3 1 from rfl)).choose⟩

namespace TriGrid
variable {n h : ℕ}

private theorem sector_at_zero (hn : 3 ≤ n) :
    sec n ⟨0,by omega⟩ = tri 0 1 (root n) := by simp [sec,tri]

theorem sector_rotations (hn : 3 ≤ n) :
    Tiling (frame n 1) (fun i : Fin n => Common.sym n (false,i) '' tri 0 1 (root n)) := by
  have he (i : Fin n) : Common.sym n (false,i) '' tri 0 1 (root n) = sec n i := by
    rw [tri,iso_hull,image_insert_eq,image_insert_eq,image_singleton]
    simp [Common.sym_apply,sec,pow_succ]
  simp_rw [he]
  exact sector_tiling hn

theorem sector_interior (hn : 3 ≤ n) : (interior (tri 0 1 (root n))).Nonempty := by
  rw [← sector_at_zero hn]
  exact (sector_cell hn _).thick

theorem fundamental_eq (hn : 3 ≤ n) :
    Fundamental.triangle hn = tri 0 1 ((1 + root n) / 2) := by
  rw [Fundamental.triangle,Fan.half_slice,Fan.slice_hull (by norm_num)]
  change (Fundamental.base hn).toLinearMap '' _ = _
  rw [LinearMap.image_convexHull,image_insert_eq,image_insert_eq,image_singleton,Set.insert_comm]
  change convexHull ℝ ({Fundamental.base hn (0,0),Fundamental.base hn (1,0),
    Fundamental.base hn (1/2,1/2)} : Set ℂ) = _
  simp [Fundamental.base_apply,tri]
  congr 4
  ring

private theorem post_rotate (i : Fin n) {f : Iso} (hf : Parallel f) :
    ∃ a b : ℂ, ‖a‖ = 1 ∧ ∀ z, (f.trans (Common.sym n (false,i))) z = a*z+b := by
  obtain ⟨t,ht|ht⟩ := hf
  · refine ⟨root n ^ i.val,root n ^ i.val * t,by simp [root],fun z => ?_⟩
    simp [Common.sym_apply,ht,mul_add]
  · refine ⟨-(root n ^ i.val),root n ^ i.val * t,by simp [root],fun z => ?_⟩
    simp [Common.sym_apply,ht,mul_add]

theorem sector_grid (hn : 3 ≤ n) (hh : 0 < h) :
    ∃ D : Dissection n (n*h^2), D.P = shrink h (tri 0 1 (root n)) ∧
      ∀ i, ∃ a b : ℂ, ‖a‖ = 1 ∧ ∀ z, D.f i z = a*z + b := by
  obtain ⟨f,hf,hP⟩ := tile_triangle (sector_interior hn) hh
  have hc := shrink_cell (sector_cell hn ⟨0,by omega⟩) hh
  rw [sector_at_zero hn] at hc
  have ht := (TriGrid.refine (sector_rotations hn) hP).reindex finProdFinEquiv.symm
  exact ⟨⟨_,_,region_cell hc,hc.thick,ht.cover,ht.apart⟩, rfl,
    fun _ => post_rotate _ (hf _)⟩

theorem fundamental_grid (hn : 3 ≤ n) (hh : 0 < h) :
    ∃ D : Dissection n (2*n*h^2), D.P = shrink h (Fundamental.triangle hn) := by
  have hc := Fundamental.triangle_cell hn
  have hT := Fundamental.full_tiling hn
  rw [fundamental_eq hn] at hc hT
  obtain ⟨f,_,hP⟩ := tile_triangle hc.thick hh
  let r := (Fintype.equivFinOfCardEq
    (show Fintype.card ((Bool × Fin n) × Fin (h^2)) = 2*n*h^2 by simp)).symm
  have ht := (TriGrid.refine hT hP).reindex r
  have hp := shrink_cell hc hh
  exact ⟨⟨_,_,region_cell hp,hp.thick,ht.cover,ht.apart⟩, by rw [fundamental_eq hn]⟩

end TriGrid

/-- Apply the same square grid to every full sector, with no reflections. -/
theorem polygon_sector_square {n h : ℕ} (hn : 3 ≤ n) (hh : 0 < h) :
    Splits n (n*h^2) := ⟨(sector_grid hn hh).choose⟩

/-- Apply the grid to all 2n fundamental triangles. -/
theorem polygon_fundamental_square {n h : ℕ} (hn : 3 ≤ n) (hh : 0 < h) :
    Splits n (2*n*h^2) := ⟨(fundamental_grid hn hh).choose⟩

end Poly
