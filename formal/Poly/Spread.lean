module

public import Poly.Fundamental
public import Poly.DiameterBasic

@[expose] public section

/-! Spreading the fundamental triangle over all vertices. This strengthens
the diameter-preserving construction in pent6/直径.md: every piece will
contain every vertex, while still having disjoint interior from all others. -/
noncomputable section
namespace Poly
open Set Hepta Complex Common
open scoped ComplexConjugate

namespace Fundamental
variable {n : ℕ}

/-- Right multiplication by a rotation permutes the labels. -/
theorem shift_label (hn : 0 < n) (a : Bool × Fin n) (j : Fin n) :
    ∃ b, (sym n (false,j)).trans (sym n b) = sym n a := by
  let : NeZero n := ⟨hn.ne'⟩
  let w := if a.1 then conj (root n ^ j.val) else root n ^ j.val
  have hw : w ^ n = 1 := by
    unfold w
    split <;> simp only [← map_pow,root_pow_n hn,map_one]
  have hw' : w ≠ 0 := by
    intro h
    rw [h,zero_pow hn.ne'] at hw
    exact zero_ne_one hw
  have he : (root n ^ a.2.val / w)^n = 1 := by
    rw [div_pow, root_pow_n hn, hw, div_one]
  obtain ⟨q,hq,hq'⟩ := (root_primitive hn).eq_pow_of_pow_eq_one he
  refine ⟨(a.1,⟨q,hq⟩),IsometryEquiv.ext fun z => ?_⟩
  rw [IsometryEquiv.trans_apply, sym_apply, sym_apply, sym_apply]
  simp only [Bool.false_eq_true, ite_false, map_mul, hq']
  have hmul := div_mul_cancel₀ (root n ^ a.2.val) hw'
  by_cases h : a.1 = true <;> simp only [w,h,Bool.false_eq_true,↓reduceIte] at hmul ⊢ <;> rw [← mul_assoc, hmul]

/-- The i-th subtriangle is carried to vertex i. The rotation is part of the
definition of the one prototype, never a separate motion in a placement. -/
def petal (hn : 3 ≤ n) (i : Fin n) : Set ℂ :=
  sym n (false,i) '' (base hn '' Fan.blade i)

def spread (hn : 3 ≤ n) : Set ℂ := ⋃ i, petal hn i

theorem petal_region (hn : 3 ≤ n) (i : Fin n) : Region (petal hn i) :=
  (region_cell (Fan.slice_cell _ (Fan.blade_width i))).image _

theorem spread_region (hn : 3 ≤ n) : Region (spread hn) := region_iUnion (petal_region hn)

theorem spread_thick (hn : 3 ≤ n) : (interior (spread hn)).Nonempty := by
  let i : Fin n := ⟨0, by omega⟩
  apply Set.Nonempty.mono (interior_mono (subset_iUnion (petal hn) i))
  rw [petal, ← iso_int]
  exact (Fan.slice_cell _ (Fan.blade_width i)).thick.image _

theorem spread_contains (hn : 3 ≤ n) : crown n 1 ⊆ spread hn := by
  have hp : 0 < n := by omega
  let : NeZero n := ⟨hp.ne'⟩
  intro z hz
  obtain ⟨j,hj,rfl⟩ := (root_primitive hp).eq_pow_of_pow_eq_one
    (show z^n = 1 from Eq.trans hz (one_pow _))
  let i : Fin n := ⟨j,hj⟩
  refine mem_iUnion.mpr ⟨i,_,⟨(1,0),Fan.blade_tip i,rfl⟩,?_⟩
  simp [sym_apply,base_apply,i]

theorem spread_tiling (hn : 3 ≤ n) :
    Tiling (frame n 1) (fun a => sym n a '' spread hn) := by
  have hp : 0 < n := by omega
  have h := (full_tiling hn).bind (fun a => (Fan.blade_tiling (base hn) hp).image (sym n a))
  simp_rw [spread, image_iUnion]
  apply Tiling.group (B := fun a j => sym n a '' petal hn j) _
    (fun a j => ((petal_region hn j).image _).closed)
  apply h.relabel _ _ rfl
  · rintro ⟨a,j⟩
    rw [← iso_int]
    exact (Fan.slice_cell _ (Fan.blade_width j)).thick.image _
  · rintro ⟨a,j⟩
    obtain ⟨b,hb⟩ := shift_label hp a j
    refine ⟨(b,j),?_⟩
    change sym n b '' (sym n (false,j) '' _) = sym n a '' _
    rw [← hb,image_image]
    rfl

theorem sym_crown (hn : 0 < n) (a : Bool × Fin n) : sym n a '' crown n 1 = crown n 1 := by
  have ht : sym n a '' frame n 1 = frame n 1 :=
    crown_motion hn _ (sym_zero a) (show (1 : ℂ) ∈ crown n 1 from rfl) (sym_one a)
  have aux (f : Iso) (hf : f '' frame n 1 = frame n 1) (hz : f 0 = 0) :
      f '' crown n 1 ⊆ crown n 1 := by
    rintro _ ⟨x,hx,rfl⟩
    have hm := mem_image_of_mem f (subset_convexHull ℝ (crown n 1) hx)
    apply unit_crown hn (hf ▸ hm)
    rw [← dist_zero_right, ← hz, f.dist_eq, dist_zero_right, crown_unit hn norm_one hx]
  refine Subset.antisymm (aux _ ht (sym_zero _)) ?_
  intro x hx
  have hi : (sym n a).symm '' frame n 1 = frame n 1 := by
    rw [← ht, IsometryEquiv.image_symm, preimage_image_eq _ (sym n a).injective, ht]
  exact ⟨_,aux _ hi ((sym n a).symm_apply_eq.mpr (sym_zero _).symm)
    (mem_image_of_mem _ hx), IsometryEquiv.apply_symm_apply ..⟩

end Fundamental
end Poly
