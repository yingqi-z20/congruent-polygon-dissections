module

public import Poly.TriSevenHalfPeak

@[expose] public section

/-! Two explicit interior rays from the corner and from a side.
Together they determine the maximal shifted corner and will yield
an overlap at the origin. -/
noncomputable section
namespace Poly.TriSeven
open Set Hepta Complex Filter Topology

def q (u : ℂ) := (1/3:ℝ) • ((1:ℂ)-u)
def r (u : ℂ) := (10/3:ℝ) • (1:ℂ) + (8/3:ℝ) • u

variable {P : Set ℂ} {a b f d e u x : ℂ}

namespace Third
variable (hu : Third u)
include hu

theorem q_re : (q u).re = 1/2 := by
  rw [q,smul_re,smul_eq_mul,sub_re,one_re,hu.real]
  norm_num

theorem q_B : B u (q u) = 0 := by
  have he : B u u = -1/2 := by rw [B,← pow_two,hu.square.real]
  rw [q,B_smul,B_sub,hu.B_one,he]
  norm_num

theorem q_C : C u (q u) = -1/2 := by
  have he : C u u = 1 := by rw [C,← pow_succ,hu.cube,one_re]
  rw [q,C_smul,C_sub,hu.C_one,he]
  norm_num

theorem q_sum : q u + q (u^2) = 1 := by
  apply hu.same
  · rw [add_re,hu.q_re,hu.square.q_re,one_re]
    norm_num
  · rw [C_add,hu.q_C,hu.C_one,show C u (q (u^2)) = 0 from hu.square.q_B]
    norm_num

theorem r_re : (r u).re = 2 := by
  simp only [r,add_re,smul_re,smul_eq_mul,one_re,hu.real]
  norm_num

theorem r_B : B u (r u) = -3 := by
  have he : B u u = -1/2 := by rw [B,← pow_two,hu.square.real]
  simp only [r,B_add,B_smul,hu.B_one,he]
  norm_num

theorem r_C : C u (r u) = 1 := by
  linarith [hu.total (r u),hu.r_re,hu.r_B]

theorem r_ne : r u ≠ 0 := fun h => by
  have he := hu.r_re
  rw [h,zero_re] at he
  norm_num at he

end Third
namespace Half
variable (h : Half P a b f d e)
include h

theorem forced (hu : Third u) (ha : 1/2 < x.re) (hb : -1/2 < B u x)
    (hc : -1/2 < C u x) (hn : 1/3 < normSq x) : x ∈ P := by
  have hx := (hu.mem x).mpr ⟨by linarith,hb.le,hc.le⟩
  rcases h.toPairs.core.cover hu hx with hh|hh|hh|hh
  · exact hh
  · have hs := h.span hh
    rw [normSq_sub,rot_norm hu.unit,normSq_one,map_one,mul_one] at hs
    change normSq x + 1 - 2 * B u x ≤ 4/3 at hs
    linarith [hu.total x]
  · have hs := h.span hh
    rw [normSq_sub,rot_norm hu.square.unit,normSq_one,map_one,mul_one] at hs
    change normSq x + 1 - 2 * C u x ≤ 4/3 at hs
    linarith [hu.total x]
  · exact (hn.not_ge (h.upper hh)).elim

theorem forced_open (hu : Third u) (ha : 1/2 < x.re) (hb : -1/2 < B u x)
    (hc : -1/2 < C u x) (hn : 1/3 < normSq x) : x ∈ interior P := by
  let W := {z : ℂ | 1/2 < z.re ∧ -1/2 < B u z ∧ -1/2 < C u z ∧ 1/3 < normSq z}
  have hs : W ⊆ P := fun _ ⟨h₁,h₂,h₃,h₄⟩ => h.forced hu h₁ h₂ h₃ h₄
  have ho : IsOpen W := by
    change IsOpen ({z : ℂ | 1/2 < z.re} ∩ ({z | -1/2 < B u z} ∩
      ({z | -1/2 < C u z} ∩ {z | 1/3 < normSq z})))
    refine IsOpen.inter (isOpen_lt continuous_const continuous_re) (IsOpen.inter
      (isOpen_lt continuous_const ?_) (IsOpen.inter (isOpen_lt continuous_const ?_)
      (isOpen_lt continuous_const continuous_normSq)))
    · exact continuous_re.comp (continuous_const.mul continuous_id' : Continuous fun z => u*z)
    · exact continuous_re.comp (continuous_const.mul continuous_id' : Continuous fun z => u^2*z)
  exact interior_maximal hs ho (show x ∈ W from ⟨ha,hb,hc,hn⟩)

theorem side (hu : Third u) : mark P (q u) (r u) = 1 := by
  apply mark_along
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0:ℝ) < 1/6)] with t ht
  obtain ⟨ht,ht'⟩ := ht
  have hn := hu.norm_coords (q u + t • r u)
  apply h.forced_open hu <;>
    simp only [add_re,smul_re,smul_eq_mul,B_add,B_smul,C_add,C_smul,hu.q_re,hu.q_B,hu.q_C,
      hu.r_re,hu.r_B,hu.r_C] at hn ⊢ <;> nlinarith [sq_nonneg t]

theorem apex (hu : Third u) : mark P 1 (u*r u) = 1 := by
  apply mark_along
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0:ℝ) < 1/20)] with t ht
  obtain ⟨ht,ht'⟩ := ht
  have he : (u*r u).re = -3 := hu.r_B
  have hn := hu.norm_coords (1 + t • (u*r u))
  apply h.forced_open hu <;>
    simp only [add_re,smul_re,smul_eq_mul,B_add,B_smul,C_add,C_smul,one_re,hu.B_one,hu.C_one,
      he,Third.B_rot,hu.C_rot,hu.r_re,hu.r_C] at hn ⊢ <;> nlinarith [sq_nonneg t]

theorem support (hu : Third u) : 1/2 ≤ (1+d).re - C u (1+d) := by
  have hh := h.peak (shifted d (mark_mem h.reg (h.side hu.square)))
  rw [show q (u^2)+d = 1+d-q u by linear_combination hu.q_sum] at hh
  change normSq (1+d-q u) ≤ normSq (1+d) at hh
  have hn := hu.norm_coords (1+d-q u)
  rw [sub_re,B_sub,C_sub,hu.q_re,hu.q_B,hu.q_C] at hn
  linarith [hu.norm_coords (1+d)]

theorem orientation : ∃ u, Third u ∧ 0 ≤ C u (1+d) := by
  rcases h.negative omega_third with hx|hx
  · have hh := (cone omega_third h.toPairs.core.sub hx).2
    rw [C_neg,omega_third.C_rot] at hh
    refine ⟨ω^2,omega_third.square,?_⟩
    rw [omega_third.C_swap]
    linarith [omega_third.total (1+d)]
  · have hh := (cone omega_third h.toPairs.core.sub hx).1
    rw [B_neg,omega_third.B_rot₂] at hh
    exact ⟨ω,omega_third,by linarith [omega_third.total (1+d)]⟩

theorem sharp (hu : Third u) (hc : 0 ≤ C u (1+d)) :
    (1+d).re = 1/2 ∧ C u (1+d) = 0 ∧ normSq (1+d) = 1/3 := by
  have h₀ := h.support hu
  have h₁ := hu.total (1+d)
  have h₂ := hu.norm_coords (1+d)
  have h₃ := h.bound (shifted d h.corner)
  have h₄ : 1/2 ≤ (1+d).re := by linarith
  have h₅ : B u (1+d) ≤ -1/2 := by linarith
  have h₆ : 1/4 ≤ B u (1+d)^2 := by nlinarith
  have h₇ : (1+d).re = 1/2 := by nlinarith [sq_nonneg (C u (1+d))]
  exact ⟨h₇,by linarith,by nlinarith [sq_nonneg (C u (1+d))]⟩

end Half
end Poly.TriSeven
