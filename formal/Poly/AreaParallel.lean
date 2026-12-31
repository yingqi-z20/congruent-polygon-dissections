module

public import Poly.AreaParaMeasure

@[expose] public section

/-! There are exactly two normalized directions parallel to any nonzero
edge, and the endpoint contribution along that edge is its determinant. -/

noncomputable section
namespace Poly.Area
open Set Hepta Complex MeasureTheory Function HexStrip Diam

variable {a b u v d : ℂ}

theorem direction_pair (hd : d ≠ 0) (hu : u ≠ 0) :
    ∃ x : Circle, ∀ y : Circle, height ((y:ℂ)*d) u = 0 ↔ y = x ∨ y = -x := by
  let r := ‖u/d‖
  have hr : 0 < r := norm_pos_iff.mpr (div_ne_zero hu hd)
  let x : Circle := ⟨(u/d)/(r:ℂ), by
    change (u/d)/(r:ℂ) ∈ Metric.sphere (0:ℂ) 1
    rw [mem_sphere_zero_iff_norm,norm_div,Complex.norm_real,Real.norm_of_nonneg hr.le]
    exact div_self hr.ne'⟩
  have he : u = r • ((x:ℂ)*d) := by
    change u = r • ((u/d)/(r:ℂ)*d)
    rw [real_smul,← mul_assoc,mul_div_cancel₀ _ (show (r:ℂ) ≠ 0 by exact_mod_cast hr.ne'),
      div_mul_cancel₀ _ hd]
  refine ⟨x,fun y => ?_⟩
  constructor
  · intro hy
    obtain ⟨t,ht⟩ := (height_eq (mul_ne_zero (Circle.coe_ne_zero y) hd) (x := 0) (y := u)).mp
      (by rw [hy,map_zero])
    rw [zero_add] at ht
    have hm : |t| = r := by
      have h := congrArg norm (ht.symm.trans he)
      simp only [norm_smul,Real.norm_eq_abs,norm_mul,Circle.norm_coe,one_mul,abs_of_pos hr] at h
      exact mul_right_cancel₀ (norm_ne_zero_iff.mpr hd) h
    rcases le_total 0 t with h | h
    · rw [abs_of_nonneg h] at hm
      rw [hm] at ht
      exact .inl (Circle.ext (mul_right_cancel₀ hd
        (smul_right_injective ℂ hr.ne' (ht.symm.trans he))))
    · rw [abs_of_nonpos h] at hm
      have ht' : t = -r := by linarith
      rw [ht',neg_smul] at ht
      right
      apply Circle.ext
      rw [Circle.coe_neg]
      apply mul_right_cancel₀ hd
      apply smul_right_injective ℂ hr.ne'
      dsimp only
      rw [neg_mul,smul_neg,← he,ht,neg_neg]
  · rintro (rfl | rfl)
    · rw [he,map_smul,height_self,smul_zero]
    · rw [Circle.coe_neg,neg_mul,height_neg,he,map_smul,height_self,smul_zero,neg_zero]

open Classical in
def contribution (u d w : ℂ) (y : Circle) :=
  if height ((y:ℂ)*d) u = 0 then w else 0

theorem contribution_sum (hd : d ≠ 0) (hu : u ≠ 0) (w : ℂ) :
    HasFiniteSupport (contribution u d w) ∧ (∑ᶠ y, contribution u d w y) = 2*w := by
  classical
  obtain ⟨x,hx⟩ := direction_pair hd hu
  let F : Finset Circle := {x,-x}
  have hne : x ≠ -x := by
    intro h
    have h' := congrArg (fun z : Circle => (z:ℂ)) h
    change (x:ℂ) = ↑(-x:Circle) at h'
    rw [Circle.coe_neg] at h'
    apply Circle.coe_ne_zero x
    linear_combination h' / 2
  have hf : support (contribution u d w) ⊆ F := by
    intro y hy
    have h : height ((y:ℂ)*d) u = 0 := by_contra fun h => hy (ite_eq_right h)
    simpa [F] using (hx y).mp h
  refine ⟨F.finite_toSet.subset hf,?_⟩
  rw [finsum_eq_sum_of_support_subset _ hf]
  simp [F,hne,contribution,hx,two_mul]

theorem weight_along (hd : d ≠ 0) (h : height d b = height d a) :
    areaWeight d b - areaWeight d a = wedge a b := by
  have hf := foot_same hd h
  have hw := foot_parallel d a b
  rw [hf,wedge_sub_left,wedge_sub_right,wedge_sub_right,wedge_self,wedge_swap a (foot d a)] at hw
  rw [areaWeight,areaWeight,hf]
  linear_combination -hw

theorem height_independent (hd : d ≠ 0) (hu : u ≠ 0) (hv : height u v ≠ 0)
    (h : height d u = 0) : height d v ≠ 0 := by
  intro h'
  obtain ⟨r,hr⟩ := (height_eq hd (x := 0) (y := u)).mp (by rw [h,map_zero])
  obtain ⟨s,hs⟩ := (height_eq hd (x := 0) (y := v)).mp (by rw [h',map_zero])
  rw [zero_add] at hr hs
  have hne : r ≠ 0 := fun e => hu (by rw [hr,e,zero_smul])
  have he : height u d = 0 := by
    have h₀ : height u (r • d) = 0 := hr ▸ height_self u
    rw [map_smul,smul_eq_mul] at h₀
    exact (mul_eq_zero.mp h₀).resolve_left hne
  exact hv (by rw [hs,map_smul,he,smul_zero])

end Poly.Area
