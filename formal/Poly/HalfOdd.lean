module

public import Poly.HalfOddStabilizer

@[expose] public section

/-!
A closed half of a regular polygon with an odd number of sides cannot
be partitioned into two congruent finite polygonal unions. Relative
placements may reverse orientation. The two forced line stabilizers
imply that the motion fixes the midpoint of the cut edge. The final
test marks the tangent pointing away from this midpoint at distance
equal to the width. It has odd score on the upper half.
-/
noncomputable section
namespace Poly.HalfOdd
open Set Hepta Complex
open scoped Classical
variable {n m j : ℕ} {P : Set ℂ} {g : Iso}

def radial (m : ℕ) : Weight := fun z d => bit (z = foot m + width m • d)

theorem radial_invariant (hg : g (foot m) = foot m) : Invariant g (radial m) := by
  intro z d
  have he : foot m + width m • lin g d = g (foot m + width m • d) := by
    rw [iso_move,map_smul,hg]
  simp only [radial,he,g.injective.eq_iff]

private theorem radial_unit (hm : 0 < m) {z d : ℂ} (hz : ‖z‖ = 1) (hd : ‖d‖ = 1)
    (he : z = foot m + width m • d) : d = 1 ∧ z = 1 := by
  have h₁ : d.re*d.re+d.im*d.im = 1 := by rw [← normSq_apply,← Complex.sq_norm,hd,one_pow]
  have h₂ : z.re*z.re+z.im*z.im = 1 := by rw [← normSq_apply,← Complex.sq_norm,hz,one_pow]
  rw [he] at h₂
  simp only [add_re,add_im,smul_re,smul_im,foot_re,foot_im,smul_eq_mul,zero_add] at h₂
  have h₃ : 2*(vertex m m).re*width m*(d.re-1) = 0 := by
    unfold width at h₂ ⊢
    linear_combination h₂ - (1-(vertex m m).re)^2 * h₁
  have h₄ : d.re = 1 := sub_eq_zero.mp ((mul_eq_zero.mp h₃).resolve_left
    (mul_ne_zero (mul_ne_zero two_ne_zero (vertex_left hm).ne) (width_pos hm).ne'))
  have hd' : d = 1 := Complex.ext h₄ (by rw [one_im]; nlinarith)
  exact ⟨hd',he.trans (by rw [hd']; exact (base_eq m).symm)⟩

private theorem radial_above (hm : 0 < m) (hj : 0 < j) (hj' : j ≤ m)
    {d : ℂ} (hd : ‖d‖ = 1) : radial m (vertex m j) d = 0 := by
  apply bit_false
  intro he
  have h := vertex_upper hj hj'
  rw [(radial_unit hm (vertex_norm m j) hd he).2,one_im] at h
  exact lt_irrefl _ h

private theorem radial_foot (hm : 0 < m) {d : ℂ} (hd : ‖d‖ = 1) :
    radial m (foot m) d = 0 := by
  apply bit_false
  intro h
  exact smul_ne_zero (width_pos hm).ne' (norm_ne_zero_iff.mp (hd.trans_ne one_ne_zero))
    (add_eq_left.mp h.symm)

private theorem radial_side (hm : 0 < m) (hj : j < m) :
    sideScore (radial m) (vertex m j) (vertex m (j+1)) = 0 := by
  have hne : vertex m (j+1) - vertex m j ≠ 0 :=
    ccw_ne (c := 0) (by rw [ccw_rot]; exact sec_ccw hm j)
  obtain ⟨d,hd,he⟩ := unit_dir hne
  have hh := vertex_upper (Nat.succ_pos j) hj
  have h (e : ℂ) (hu : ‖e‖ = 1) (hs : e = d ∨ e = -d) : radial m (vertex m j) e = 0 := by
    apply bit_false
    intro hp
    obtain ⟨h₁,h₂⟩ := radial_unit hm (vertex_norm m j) hu hp
    have hz : d.im = 0 := by
      rcases hs with rfl|rfl <;> simpa using congrArg im h₁
    rw [he,add_im,smul_im,h₂,one_im,hz,smul_zero,zero_add] at hh
    exact lt_irrefl _ hh
  have hd' : ‖-d‖ = 1 := by rwa [norm_neg]
  rw [sideScore_value _ hd (norm_ne_zero_iff.mpr hne) he,
    radial_above hm (Nat.succ_pos j) hj hd,radial_above hm (Nat.succ_pos j) hj hd',
    h _ hd (Or.inl rfl),h _ hd' (Or.inr rfl)]
  norm_num

theorem radial_score (hm : 0 < m) : score (radial m) (upper (2*m+1)) = 1 := by
  rw [score_upper hm,Finset.sum_eq_zero (fun j hj => radial_side hm (Finset.mem_range.mp hj)),
    sideScore_value _ norm_one (width_pos hm).ne' (base_eq m),
    sideScore_value _ norm_I (rise_pos hm).ne' (half_side_eq m)]
  have h₁ : radial m 1 1 = 1 := bit_true (base_eq m)
  have h₂ : radial m 1 (-1) = 0 :=
    bit_false fun h => (by norm_num : (-1:ℂ) ≠ 1) (radial_unit hm norm_one (by simp) h).1
  rw [h₁,h₂,radial_foot hm norm_one,radial_foot hm (by simp : ‖(-1:ℂ)‖ = 1),
    radial_foot hm norm_I,radial_foot hm (by simp : ‖-I‖ = 1),
    radial_above hm hm le_rfl norm_I,radial_above hm hm le_rfl (by simp : ‖-I‖ = 1)]
  norm_num

theorem no_bisection (hn : 3 ≤ n) (ho : Odd n) : ¬ Bisects (upper n) P g := by
  intro h
  obtain ⟨m,rfl⟩ := ho
  have hm : 0 < m := by omega
  have hg := stabilizers_fix (h.horizontal hm) (h.vertical hm)
  obtain ⟨k,hk⟩ := h.even (radial_invariant hg)
  rw [radial_score hm] at hk
  omega

theorem no_two_parts (hn : 3 ≤ n) (ho : Odd n) (hp : Region P) (f h : Iso)
    (hc : f '' P ∪ h '' P = upper n)
    (ha : Disjoint (interior (f '' P)) (interior (h '' P))) : False := by
  have he : (f.symm.trans h) '' (f '' P) = h '' P := by simp [image_image]
  exact no_bisection (P := f '' P) (g := f.symm.trans h) hn ho
    ⟨hp.image f,by rwa [he],by rwa [he]⟩

/-- Includes either side of every symmetry axis, as well as every
isometric copy of such a half. -/
theorem no_two_congruent (hn : 3 ≤ n) (ho : Odd n) (hp : Region P) (u f h : Iso)
    (hc : f '' P ∪ h '' P = u '' upper n)
    (ha : Disjoint (interior (f '' P)) (interior (h '' P))) : False := by
  have hs (k : Iso) : (k.trans u.symm) '' P = u.symm '' (k '' P) := by rw [image_image]; rfl
  apply no_two_parts hn ho hp (f.trans u.symm) (h.trans u.symm)
  · rw [hs,hs,← image_union,hc]
    simp [image_image]
  · rwa [hs,hs,← iso_int u.symm,← iso_int u.symm,disjoint_image_iff u.symm.injective]

end Poly.HalfOdd
