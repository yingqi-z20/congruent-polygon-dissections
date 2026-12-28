module
public import Hepta.TriplePower

@[expose] public section
noncomputable section
namespace Hepta.Mirror.Frame
open Complex Jet
open scoped ComplexConjugate

open Gr Finset
variable (F : Frame) {j k : ℕ}

theorem opposition {x y : ℂ} (h : bal x y) (h' : bal (-x) (-y)) (hn : x ≠ y) :
    x = conj y := by
  simp only [bal,map_neg] at h h'
  have he : (x-y)*(x-conj y)=0 := by
    linear_combination (x-1)/2*h - (x+1)/2*h'
  exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left (sub_ne_zero.mpr hn))

theorem lone {b} (hc : F.count b = 1) (hs : F.component j b = conj (F.component j b)) :
    ∃ i, F.u i ^ (j*2)=1 := by
  obtain ⟨i,he⟩ := card_eq_one.mp hc
  rw [component,← sum_filter,he,sum_singleton,← Circle.coe_pow,
    ← inv_eq_conj (Circle.norm_coe _)] at hs
  refine ⟨i,?_⟩
  apply Circle.ext
  rw [pow_mul,Circle.coe_pow,sq,Circle.coe_one]
  nth_rw 1 [hs]
  exact inv_mul_cancel₀ (Circle.coe_ne_zero _)

theorem component_null {b} (hc : F.count b=0) (j) : F.component j b = 0 := by
  rw [component,← sum_filter,card_eq_zero.mp hc,sum_empty]

theorem common_real (he : F.component j false = conj (F.component j true))
    (ha : ¬F.D.agrees j) (hk : F.D.agrees (7*j)) :
    ∃ i, F.u i ^ (7*j*2)=1 := by
  have e := F.keep_pair (b:=true) he
  rw [swapConj_true,F.eq_parts.mp hk] at e
  have hx := F.sizes
  rcases (show F.count false=0 ∨ F.count false=1 ∨ F.count true=1 ∨ F.count true=0
    by omega) with h|h|h|h
  · rw [F.component_null h] at he
    have hw := congrArg (starRingEnd ℂ) he
    rw [map_zero,starRingEnd_self_apply] at hw
    exact (ha (F.eq_parts.mpr (by rw [F.component_null h,hw]))).elim
  · exact F.lone h (by rw [F.eq_parts.mp hk];exact e)
  · exact F.lone h e
  rw [F.component_null h,map_zero] at he
  exact (ha (F.eq_parts.mpr (by rw [F.component_null h,he]))).elim

end Hepta.Mirror.Frame

