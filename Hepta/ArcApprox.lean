module
public import Hepta.ArcPlan

@[expose] public section
noncomputable section
namespace Hepta.Arc
open Complex
open scoped ComplexConjugate

open Q42 Petal
variable {ρ : ℂ}


theorem pyth {z : ℂ} (h : ‖z‖=1) : z.re*z.re + z.im*z.im = 1 := by
  rw [← normSq_apply,← Complex.sq_norm,h,one_pow]

theorem limits (h : Compass ρ) :
    0 < 1-ρ.re ∧ 1-ρ.re ≤ 112/10000 ∧
    148/1000 ≤ |ρ.im| ∧ 173/100 ≤ |(vertical ρ).im| := by
  have hh := h.estimate 1
  norm_num [H,C,abs_le] at hh
  have lo : 9888/10000 ≤ ρ.re := by linarith
  have hi : ρ.re ≤ 9889/10000 := by linarith
  refine ⟨by linarith,by linarith,?_,?_⟩
  · nlinarith [sq_abs ρ.im,abs_nonneg ρ.im,pyth h.norm]
  · have hv := axisNorm h
    rw [Complex.sq_norm,normSq_apply,Axis.re h] at hv
    nlinarith [sq_abs (vertical ρ).im,abs_nonneg (vertical ρ).im]

theorem local_angle (h : Compass ρ) (v : ℂ) (hv : ‖v‖=1) (hl : (ρ*v).re ≤ v.re)
    (hr : (conj ρ*v).re ≤ v.re) : ∃ w, Segment.first.contains w ∧ unit ρ w=v := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := limits h
  simp only [mul_re,conj_re,conj_im] at hl hr
  have hh : |ρ.im| * |v.im| ≤ (1-ρ.re)*v.re := by
    rw [← abs_mul,abs_le]
    constructor <;> linarith only [hl,hr]
  have hpos := nonneg_of_mul_nonneg_right
    ((mul_nonneg (abs_nonneg _) (abs_nonneg _)).trans hh) h₁
  have hub := (abs_le.mp ((abs_re_le_norm v).trans_eq hv)).2
  have he : |v.im| ≤ 11/500*(|(vertical ρ).im| * (1+v.re)) := by
    have h₅ := mul_le_mul_of_nonneg_right h₄ (show 0 ≤ 1+v.re by linarith)
    have h₆ := (mul_le_mul_of_nonneg_right h₃ (abs_nonneg v.im)).trans
      (hh.trans (mul_le_mul_of_nonneg_right h₂ hpos))
    linarith only [h₅,h₆,hub]
  let d := (vertical ρ).im*(1+v.re)
  have hd : 0 < |d| := by
    unfold d
    rw [abs_mul]
    exact mul_pos (by linarith) (abs_pos.mpr (by linarith))
  let w := v.im/d
  refine ⟨w,?_,?_⟩
  · have hw : |w| ≤ 11/500 := by
      rw [show w=v.im/d from rfl,abs_div,div_le_iff₀ hd]
      rw [show d=(vertical ρ).im*(1+v.re) from rfl,abs_mul,abs_of_pos (by linarith : 0<1+v.re)]
      exact he
    norm_num [Segment.contains,Segment.first,eval,D]
    rw [abs_le] at hw
    constructor <;> linarith
  · have hw : w*((vertical ρ).im*(1+v.re)) = v.im := div_mul_cancel₀ _ (abs_pos.mp hd)
    have hx : (vertical ρ).im*w*v.im = 1-v.re := by
      apply mul_right_cancel₀ (show 1+v.re≠0 by linarith)
      linear_combination v.im*hw + pyth hv
    rw [unit,div_eq_iff (den_ne h _),den]
    apply Complex.ext <;> simp only [add_re,one_re,mul_re,ofReal_re,ofReal_im,sub_re,
      sub_im,one_im,add_im,mul_im,Axis.re h] <;> linarith only [hx,hw]

theorem nearest (h : Compass ρ) {u : ℂ} (hu : ‖u‖=1) :
    ∃ i : ℕ, ∃ w, Segment.first.contains w ∧ u = ρ^i*unit ρ w := by
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image
    (Finset.range 42) (fun j => (conj (ρ^j)*u).re)
    (Finset.nonempty_range_iff.mpr (by decide))
  have hm (j : ℕ) : (conj (ρ^j)*u).re ≤ (conj (ρ^i)*u).re := by
    rw [← pow_mod_eq h.prim.pow_eq_one j]
    exact hi _ (Finset.mem_range.mpr (Nat.mod_lt _ (by decide)))
  let v := conj (ρ^i)*u
  have hv : ‖v‖ = 1 := by rw [show v=conj (ρ^i)*u from rfl,norm_mul,norm_conj,h.un,hu,one_mul]
  have hl : (ρ*v).re ≤ v.re := by
    have ht := hm (41+i)
    rw [pow_add,map_mul,h.reverse 41 1 rfl,pow_one,conj_conj,mul_assoc] at ht
    exact ht
  have hr : (conj ρ*v).re ≤ v.re := by
    have ht := hm (1+i)
    rw [pow_add,pow_one,map_mul,mul_assoc] at ht
    exact ht
  obtain ⟨w,hw,he⟩ := local_angle h v hv hl hr
  refine ⟨i,w,hw,?_⟩
  rw [he,show v=conj (ρ^i)*u from rfl,← mul_assoc,mul_conj',h.un];simp

end Hepta.Arc

