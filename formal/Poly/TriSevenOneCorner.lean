module

public import Poly.TriSevenSpread

@[expose] public section

/-! Two mandatory points with radially inward probes. -/
noncomputable section
namespace Poly.TriSeven
open Hepta Set Complex Filter Topology
open scoped ComplexConjugate Real

namespace Single
variable {m : ℕ} {P : Set ℂ} {Q : Fin 4 → ℂ} {d x y : ℂ} (h : Single P Q d m)
include h

theorem outside (ha : L d^2 < normSq x) (hb : x.re < 0) : x ∉ P := by
  intro hx
  have hh := h.bound (shifted d hx)
  have he : d = ((L d-1 : ℝ) : ℂ) := by rw [ofReal_sub,ofReal_one,h.real]; ring
  rw [normSq_add] at hh
  have hc : (x*conj d).re = (L d-1)*x.re := by
    conv_lhs => rw [he,conj_ofReal,mul_comm,re_ofReal_mul]
  rw [hc] at hh
  linarith [normSq_nonneg d,mul_pos_of_neg_of_neg (sub_neg.mpr h.lt) hb]

theorem forced (ha : L d < x.re) (ha' : 1/2 < x.re) (hb : -1/2 < B ω x) (hc : -1/2 < C ω x) :
    x ∈ P := by
  have hx := (omega_third.mem x).mpr ⟨by linarith,hb.le,hc.le⟩
  have hn : L d^2 < normSq x := by
    rw [normSq_apply]
    nlinarith [h.pos,sq_nonneg x.im]
  rcases h.core.cover omega_third hx with he|he|he|he
  · exact he
  · exact (h.outside (hn.trans_eq (rot_norm omega_third.unit x).symm)
      (show B ω x < 0 by linarith [omega_third.total x]) he).elim
  · exact (h.outside (hn.trans_eq (rot_norm omega_third.square.unit x).symm)
      (show C ω x < 0 by linarith [omega_third.total x]) he).elim
  · exact (hn.not_ge (h.upper he)).elim

theorem forced_open (ha : L d < x.re) (ha' : 1/2 < x.re) (hb : -1/2 < B ω x)
    (hc : -1/2 < C ω x) : x ∈ interior P := by
  let W := {z : ℂ | L d < z.re} ∩ ({z | 1/2 < z.re} ∩
      ({z | -1/2 < B ω z} ∩ {z | -1/2 < C ω z}))
  have hs : W ⊆ P := fun _ ⟨h₁,h₂,h₃,h₄⟩ => h.forced h₁ h₂ h₃ h₄
  have ho : IsOpen W := by
    refine IsOpen.inter (isOpen_lt continuous_const continuous_re)
      (IsOpen.inter (isOpen_lt continuous_const continuous_re) (IsOpen.inter
        (isOpen_lt continuous_const ?_) (isOpen_lt continuous_const ?_)))
    · exact continuous_re.comp (continuous_const.mul continuous_id' : Continuous fun z => ω*z)
    · exact continuous_re.comp (continuous_const.mul continuous_id' : Continuous fun z => ω^2*z)
  exact interior_maximal hs ho (show x ∈ W from ⟨ha,ha',hb,hc⟩)

theorem radial (ha : L d < y.re + (1-L d)) (ha' : 0 < y.re)
    (hb : -L d/2 ≤ B ω y) (hc : -L d/2 ≤ C ω y) :
    mark (shift d P) y (-y) = 1 := by
  have ho : IsOpen {z : ℂ | L d < z.re ∧ 1/2 < z.re} := by
    change IsOpen ({z : ℂ | L d < z.re} ∩ {z | 1/2 < z.re})
    exact (isOpen_lt continuous_const continuous_re).inter (isOpen_lt continuous_const continuous_re)
  have he : y-d ∈ {z : ℂ | L d < z.re ∧ 1/2 < z.re} := by
    have hh : L d = 1 + d.re := by rw [L,add_re,one_re]
    simp only [mem_ofPred_eq,sub_re]
    exact ⟨by linarith,by linarith⟩
  have h₁ : B ω d = (1-L d)/2 := by
    have hh := congrArg (B ω) h.real
    rw [B_add,omega_third.B_one] at hh
    have ht : B ω (L d) = L d*(-1/2) := by rw [B,mul_comm,re_ofReal_mul,omega_third.real]
    linarith
  have h₂ : C ω d = (1-L d)/2 := by
    have hh := congrArg (C ω) h.real
    rw [C_add,omega_third.C_one] at hh
    have ht : C ω (L d) = L d*(-1/2) := by rw [C,mul_comm,re_ofReal_mul,omega_third.square.real]
    linarith
  rw [mark_shift]
  apply mark_along
  filter_upwards [(tend_line (y-d) (-y)).eventually (ho.eventually_mem he),
    Ioo_mem_nhdsGT (by norm_num : (0:ℝ) < 1)] with t ht ht'
  obtain ⟨ht₁,ht₂⟩ := ht'
  apply h.forced_open ht.1 ht.2
  · rw [B_add,B_sub,B_smul,B_neg,h₁]
    linarith [mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr ht₂.le),mul_pos ht₁ h.pos]
  · rw [C_add,C_sub,C_smul,C_neg,h₂]
    linarith [mul_le_mul_of_nonneg_left hc (sub_nonneg.mpr ht₂.le),mul_pos ht₁ h.pos]

theorem points {β ρ : ℝ} (hβ : 0 ≤ β) (hb : β ≤ π/12)
    (hr : 0 < ρ) (he : ρ*cap β = L d) (hx : L d < ρ*Real.cos β + (1-L d)) :
    mark (shift d P) (point ρ β) (-(point ρ β)) = 1 ∧
    mark (shift d P) (point ρ (-β)) (-(point ρ (-β))) = 1 := by
  have hh := mul_le_mul_of_nonneg_left (cap_neg hβ (by linarith [Real.pi_pos])) hr.le
  have hc := Real.cos_le_cos_of_nonneg_of_le_pi hβ (show π/3 ≤ π by linarith [Real.pi_pos])
    (by linarith [Real.pi_pos])
  rw [Real.cos_pi_div_three] at hc
  have hp := mul_pos hr (show 0 < Real.cos β by linarith)
  constructor <;> apply h.radial <;>
    simp only [point_B,point_C,point_re,neg_neg,Real.cos_neg] <;> linarith

end Single
end Poly.TriSeven
