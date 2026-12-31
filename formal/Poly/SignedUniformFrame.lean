module

public import Poly.SignedUniformBilinear

@[expose] public section

/-! A single finite linear combination represents the family of
regular-polygon imbalances for all multiples of m. -/

noncomputable section
namespace Poly.Signed.Uniform
open Set Hepta Complex Winding
open scoped ComplexConjugate
attribute [local instance] instResult

variable {Γ : AddSubgroup ℂ} {m p q : ℕ} {C a : ℂ} {x y : Vec}

theorem ratio (hm : 0 < m) (hs : Stable m Γ) (hc : C ∈ coeff m)
    (hN : conj C*C = ((q*(p+q) : ℕ) : ℂ)) (hx : x ∈ Γ.prod Γ) (hy : y ∈ Γ.prod Γ) :
    q • P m Γ (C • x) (C • y) = (p+q) • P m Γ (q • x) (q • y) := by
  rw [transfer hm hs hc hx (smul_mem hs hc hy),← mul_smul,hN,Nat.cast_smul_eq_nsmul,
    P_nsmul' m hx hy,P_nsmul m hx ((Γ.prod Γ).nsmul_mem hy q),P_nsmul' m hx hy]
  simp only [← mul_nsmul]
  rw [Nat.mul_right_comm]

def frames (m : ℕ) (s : ℂ) : Family m := fun i => piece ⊥ (frame i.val s)

theorem raw_frame (m : ℕ) {s : ℂ} (hs : s ≠ 0) : raw m 0 (s,0) (0,s) = frames m s := by
  funext i
  have hn := i.property.1
  have hp : 0 < det (s-0) (root i.val*s-0) := by
    rw [sub_zero,sub_zero,det_sector]
    exact mul_pos (normSq_pos.mpr hs) (sec_root_im_pos hn)
  simp only [raw,map_zero,atOrder_eq,mul_zero,add_zero,zero_add,A_pos _ hp,piece,
    sumRot_project]
  exact orbit_frame ⊥ hn hs

theorem double_frame (hm : 0 < m) (he : Even m) (ha : a ∈ Γ) {s : ℂ}
    (hs : s ≠ 0) (heq : a+a = s) :
    pr m Γ (frames m s) = (2:ℕ) • P m Γ (a,0) (0,a) := by
  have hx : (a,0) ∈ Γ.prod Γ := ⟨ha,Γ.zero_mem⟩
  have hy : (0,a) ∈ Γ.prod Γ := ⟨Γ.zero_mem,ha⟩
  rw [← raw_frame m hs,← F_two hm he hx hy,Prod.mk_add_mk,Prod.mk_add_mk,heq,zero_add]
  rfl

def defect (m p q : ℕ) : Family m := (p+q) • frames m 1 - q • frames m (radiusRatio p q)

theorem defect_mem (hm : 0 < m) (he : Even m) (hs : Stable m Γ) (hq : 0 < q)
    (hc : (multiplier p q : ℂ) ∈ coeff m) (ha : small q ∈ Γ) :
    defect m p q ∈ subgroup m Γ := by
  have hq' : (q:ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  have hr : (radiusRatio p q : ℂ) ≠ 0 :=
    ofReal_ne_zero.mpr (zero_lt_one.trans_le (radius_ge p q)).ne'
  have h₁ : (multiplier p q : ℂ)*small q + (multiplier p q : ℂ)*small q =
      (radiusRatio p q : ℂ) := by
    rw [← multiplier_ratio p hq,eq_div_iff hq']
    linear_combination (multiplier p q : ℂ) * small_scale hq
  have h₂ : q • small q + q • small q = 1 := by
    rw [nsmul_eq_mul]
    linear_combination small_scale hq
  have h := ratio hm hs hc (multiplier_norm p q)
    (show (small q,0) ∈ Γ.prod Γ from ⟨ha,Γ.zero_mem⟩)
    (show (0,small q) ∈ Γ.prod Γ from ⟨Γ.zero_mem,ha⟩)
  simp only [Prod.smul_mk,smul_zero,smul_eq_mul,mul_zero] at h
  have hz : pr m Γ (defect m p q) = 0 := by
    rw [defect,map_sub,map_nsmul,map_nsmul,double_frame hm he (Γ.nsmul_mem ha q) one_ne_zero h₂,
      double_frame hm he (hs.mul hc ha) hr h₁,two_nsmul,two_nsmul,nsmul_add,nsmul_add,h,
      sub_self]
  exact (QuotientAddGroup.eq_zero_iff _).mp hz

/-- Repetitions are allowed, so every coefficient may be chosen to be ±1. -/
theorem representation {f : Family m} (hf : f ∈ subgroup m Γ) :
    ∃ (ι : Type) (_ : Fintype ι) (u : ι → Template Γ) (c : ι → ℤ),
      (∀ i, |c i| = 1) ∧ f = ∑ i, c i • (u i).diff m := by
  induction hf using AddSubgroup.closure_induction with
  | mem _ hx =>
    obtain ⟨u,rfl⟩ := hx
    exact ⟨Unit,inferInstance,fun _ => u,fun _ => 1,by simp,by simp⟩
  | zero => exact ⟨Empty,inferInstance,Empty.elim,Empty.elim,by simp,by simp⟩
  | add _ _ _ _ hx hy =>
    obtain ⟨I,_,u,c,hc,rfl⟩ := hx
    obtain ⟨J,_,v,d,hd,rfl⟩ := hy
    refine ⟨I ⊕ J,inferInstance,Sum.elim u v,Sum.elim c d,?_,?_⟩
    · rintro (i|j)
      · exact hc i
      · exact hd j
    · rw [Fintype.sum_sum_type]
      rfl
  | neg _ _ hx =>
    obtain ⟨I,_,u,c,hc,rfl⟩ := hx
    exact ⟨I,inferInstance,u,fun i => -c i,by simp [hc],by simp [Finset.sum_neg_distrib]⟩

end Poly.Signed.Uniform
