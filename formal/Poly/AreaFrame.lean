module

public import Poly.AreaRing

@[expose] public section

/-! Frame computations, including even polygons where a direction
can occur at two opposite edges. -/

noncomputable section
namespace Poly.Area
open Hepta Set Complex Function Diam

variable {n : ℕ} {d x y z : ℂ}

private theorem ray_pos (P : Set ℂ) (z d : ℂ) {r : ℝ} (hr : 0 < r) :
    Ray P z (r • d) ↔ Ray P z d := by
  constructor
  · rintro ⟨hz,t,ht,hw⟩
    exact ⟨hz,t*r,mul_pos ht hr,by rwa [mul_smul]⟩
  · rintro ⟨hz,t,ht,hw⟩
    exact ⟨hz,t/r,div_pos ht hr,by rwa [smul_smul,div_mul_cancel₀ _ hr.ne']⟩

private theorem bottom_pos (P : Set ℂ) (z d : ℂ) {r : ℝ} (hr : 0 < r) :
    bottom P z (r • d) = bottom P z d := by
  have h (a : ℂ) : height (r • d) a = height d a / r := by
    change (a / (r • d)).im = (a / d).im / r
    rw [Complex.real_smul,mul_comm,← div_div,Complex.div_ofReal_im]
  have he : Low P z (r • d) ↔ Low P z d := by
    simp only [Low,h,div_le_div_iff_of_pos_right hr]
  rw [bottom,← smul_neg,ray_pos _ _ _ hr,ray_pos _ _ _ hr,he,bottom]

private theorem bottom_vertex (hn : 5 ≤ n) (hy : ‖y‖ = 1) (hd : d ≠ 0)
    (h : bottom (frame n y) z d ≠ 0) : z ∈ crown n y := by
  have hy' := norm_ne_zero_iff.mp (hy.trans_ne one_ne_zero)
  obtain ⟨a,ha,r,hr,he⟩ := (bottom_face hd h).align hn hy' hd
  have han : ‖a‖ = 1 := by
    have : ‖a/y‖ = 1 := norm_eq_one_of_pow_eq_one (n := n) (by
      rw [div_pow,show a^n = y^n from ha,div_self (pow_ne_zero _ hy')]) (by omega)
    rwa [norm_div,hy,div_one] at this
  rw [← bottom_pos _ _ _ hr,← he,frame_bottom hn hy han,
    ite_eq_left (show a^n = y^n from ha)] at h
  by_cases hza : z = a
  · exact hza ▸ ha
  by_cases hzb : z = a*root n
  · exact hzb ▸ next_mem ha (by omega)
  exact False.elim (h (by rw [bit_false hza,bit_false hzb,sub_self]))

theorem frame_vertex (hn : 5 ≤ n) (hy : ‖y‖ = 1) (hb : Body (frame n y)) (hd : d ≠ 0)
    (h : tip (frame n y) z d ≠ 0) : z ∈ crown n y := by
  rw [tip_body hb _ hd] at h
  by_cases h' : bottom (frame n y) z d = 0
  · rw [h',zero_add] at h
    exact bottom_vertex hn hy (neg_ne_zero.mpr hd) h
  exact bottom_vertex hn hy hd h'

theorem crown_eq_image (n : ℕ) (hy : ‖y‖ = 1) :
    crown n y = (fun a => a*y) '' crown n 1 := by
  have hy' := norm_ne_zero_iff.mp (hy.trans_ne one_ne_zero)
  ext z
  constructor
  · intro hz
    refine ⟨z/y,?_,div_mul_cancel₀ _ hy'⟩
    change (z/y)^n = 1^n
    rw [div_pow,show z^n = y^n from hz,div_self (pow_ne_zero _ hy'),one_pow]
  · rintro ⟨a,ha,rfl⟩
    change (a*y)^n = y^n
    rw [mul_pow,show a^n = 1^n from ha,one_pow,one_mul]

private theorem finite_bottom (hn : 5 ≤ n) (hy : ‖y‖ = 1) (hd : d ≠ 0) (w : ℂ → ℂ) :
    HasFiniteSupport (fun z => bottom (frame n y) z d • w z) := by
  apply (show (crown n y).Finite by
    rw [crown_eq_image n hy]
    exact (crown_finite (by omega)).image _).subset
  intro z hz
  apply bottom_vertex hn hy hd
  intro h
  exact hz (by simp [h])

open Classical in
private theorem edge_contribution (hn : 5 ≤ n) (hy : ‖y‖ = 1) (hx : ‖x‖ = 1) :
    (∑ᶠ z, bottom (frame n y) z (dir n x) • areaWeight (dir n x) z) =
      if x^n = y^n then root n - (root n)⁻¹ else 0 := by
  by_cases he : x^n = y^n
  · simp only [frame_bottom hn hy hx,he,↓reduceIte,sub_smul]
    let w := areaWeight (dir n x)
    have hf (a : ℂ) : HasFiniteSupport (fun z => bit (z = a) • w z) := by
      apply (finite_singleton a).subset
      intro z hz
      exact show z = a from by_contra fun h => hz (by simp [bit_false h])
    have hv (a : ℂ) : (∑ᶠ z, bit (z = a) • w z) = w a := by
      rw [finsum_eq_single _ a (fun _ hn => by simp [bit_false hn]),bit_true rfl,one_smul]
    rw [finsum_sub_distrib (hf _) (hf _),hv,hv]
    exact areaWeight_frame_edge hn _ hx
  · simp [frame_bottom hn hy hx,he]

open Classical in
private theorem edge_sum (hn : 0 < n) (y : Circle) (c : ℂ) :
    (∑ᶠ u : Circle, if (u:ℂ)^n = (y:ℂ)^n then c else 0) = n*c := by
  rw [finsum_eq_sum_of_support_subset _ (s := circleFiber n y)]
  · rw [Finset.sum_congr rfl (g := fun _ => c)
      (fun u hu => ite_eq_left ((mem_circleFiber hn y u).mp hu)),
      Finset.sum_const,card_circleFiber hn,nsmul_eq_mul]
  · intro u hu
    exact (mem_circleFiber hn y u).mpr (by_contra fun h => hu (ite_eq_right h))

theorem frame_area (hn : 5 ≤ n) (y : Circle) (hb : Body (frame n y)) :
    totalArea (root n-1) (frame n y) = (2*n:ℂ)*(root n-(root n)⁻¹) := by
  classical
  let f := fun u : Circle => if (u:ℂ)^n = (y:ℂ)^n then root n-(root n)⁻¹ else 0
  have hn' : 0 < n := by omega
  have hf : HasFiniteSupport f := by
    apply (circleFiber n y).finite_toSet.subset
    intro u hu
    exact (mem_circleFiber hn' y u).mpr (by_contra fun h => hu (ite_eq_right h))
  have hv (u : Circle) :
      sliceArea (dir n u) (frame n y) = f u + f (-u) := by
    have hd := dir_ne hn (Circle.coe_ne_zero u)
    have he := Circle.norm_coe y
    simp only [sliceArea,ev,tip_body hb _ hd,add_smul]
    rw [finsum_add_distrib (finite_bottom hn he hd _) (finite_bottom hn he (neg_ne_zero.mpr hd) _),
      edge_contribution hn he (Circle.norm_coe u)]
    rw [show -dir n u = dir n (-u:Circle) by rw [dir,dir,Circle.coe_neg,neg_mul]]
    simp only [areaWeight,dir,Circle.coe_neg,neg_mul]
    have hh := edge_contribution hn he (Circle.norm_coe (-u))
    simp only [areaWeight,dir,Circle.coe_neg,neg_mul,foot_neg_dir] at hh
    rw [hh]
    rfl
  change (∑ᶠ u : Circle, sliceArea (dir n u) (frame n y)) = _
  have hf' : HasFiniteSupport (fun u => f (-u)) := hf.comp_of_injective neg_injective
  simp_rw [hv]
  have hsum : (∑ᶠ u, f (-u)) = ∑ᶠ u, f u := finsum_comp_equiv (Equiv.neg Circle)
  rw [finsum_add_distrib hf hf',hsum]
  unfold f
  rw [edge_sum hn']
  ring

end Poly.Area
