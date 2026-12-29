module
public import Hepta.WindowPair

@[expose] public section
noncomputable section
namespace Hepta.Jet
open Complex Jet
open scoped ComplexConjugate


/-- The two adjacent first-order coefficients are a,b. The second-order
block on the pair is [[d,c],[e,f]], and the isolated diagonal is t. -/
structure Coupled where
  a : ℂ
  b : ℂ
  c : ℂ
  d : ℂ
  e : ℂ
  f : ℂ
  t : ℂ

namespace Coupled
variable (M : Coupled)
def det := M.d*M.f-M.c*M.e
def free := M.a=0 ∧ M.b=0 ∧ M.c=0 ∧ M.d=0
def across := M.a=0 ∧ M.c=0 ∧ M.d=0
def back := M.b=0 ∧ M.d=0 ∧ M.e=0
def dual := M.a=0 ∧ M.b=0 ∧ M.t=0 ∧ M.det=0

structure Law (x y z : ℂ) : Prop where
  first : y*M.a=0
  extra : z*M.b=0
  near : x*M.d + y*M.c=0
  far : M.b=0 → x*M.e+y*M.f=0
  last : M.a=0 → z*M.t=0

variable {M} {x y z : ℂ} (h : M.Law x y z)
namespace Law
include h

theorem y0 (ha : M.a ≠ 0) : y=0 := (mul_eq_zero.mp h.first).resolve_right ha
theorem z0 (hb : M.b ≠ 0) : z=0 := (mul_eq_zero.mp h.extra).resolve_right hb

theorem keepX (hc : M.c ≠ 0) (hx : x=0) : y=0 := by
  have he := h.near
  rw [hx,zero_mul,zero_add] at he
  exact (mul_eq_zero.mp he).resolve_right hc

theorem keepY (hd : M.d ≠ 0) (hy : y=0) : x=0 := by
  have he := h.near
  rw [hy,zero_mul,add_zero] at he
  exact (mul_eq_zero.mp he).resolve_right hd

theorem flat (ha : M.a ≠ 0) (hb : M.b=0) (hn : ¬ M.back) : x=0 := by
  have h₁ := h.near
  have h₂ := h.far hb
  rw [h.y0 ha,zero_mul,add_zero] at h₁ h₂
  by_contra hx
  exact hn ⟨hb,(mul_eq_zero.mp h₁).resolve_left hx,(mul_eq_zero.mp h₂).resolve_left hx⟩

theorem thin (ha : M.a=0) (ht : M.t=0) (hn : ¬ M.dual) (hb : M.b=0) : x=0 ∧ y=0 := by
  have hd : M.det ≠ 0 := fun h => hn ⟨ha,hb,ht,h⟩
  have he := h.far hb
  constructor
  · apply mul_right_cancel₀ hd
    rw [zero_mul,det]
    linear_combination M.f*h.near - M.c*he
  apply mul_right_cancel₀ hd
  rw [zero_mul,det]
  linear_combination M.d*he - M.e*h.near

end Law

theorem two (hn : ¬ M.free) :
    (∀ x y z, M.Law x y z → x=0 → z=0 → y=0) ∨
    (∀ x y z, M.Law x y z → y=0 → z=0 → x=0) ∨
    (∀ x y z, M.Law x y z → x=0 → y=0 → z=0) := by
  by_cases ha : M.a=0
  · by_cases hb : M.b=0
    · by_cases hc : M.c=0
      · exact .inr (.inl fun _ _ _ h hy _ => h.keepY (fun hd => hn ⟨ha,hb,hc,hd⟩) hy)
      exact .inl fun _ _ _ h hx _ => h.keepX hc hx
    exact .inr (.inr fun _ _ _ h _ _ => h.z0 hb)
  exact .inl fun _ _ _ h _ _ => h.y0 ha

theorem one (hu : ¬M.across) (hv : ¬M.back) (hw : ¬M.dual) :
    (∀ x y z, M.Law x y z → x=0 → y=0 ∧ z=0) ∨
    (∀ x y z, M.Law x y z → y=0 → x=0 ∧ z=0) ∨
    (∀ x y z, M.Law x y z → z=0 → x=0 ∧ y=0) := by
  by_cases ha : M.a=0
  · by_cases hbt : M.b=0 ∧ M.t=0
    · exact .inr (.inr fun _ _ _ h _ => h.thin ha hbt.2 hw hbt.1)
    have hz : ∀ x y z, M.Law x y z → z=0 := by
      intro x y z he
      by_contra hn
      exact hbt ⟨(mul_eq_zero.mp he.extra).resolve_left hn,
        (mul_eq_zero.mp (he.last ha)).resolve_left hn⟩
    by_cases hc : M.c=0
    · exact .inr (.inl fun _ _ _ h hy =>
        ⟨h.keepY (fun hd => hu ⟨ha,hc,hd⟩) hy,hz _ _ _ h⟩)
    exact .inl fun _ _ _ h hx => ⟨h.keepX hc hx,hz _ _ _ h⟩
  by_cases hb : M.b=0
  · exact .inr (.inr fun _ _ _ h _ => ⟨h.flat ha hb hv,h.y0 ha⟩)
  exact .inl fun _ _ _ h _ => ⟨h.y0 ha,h.z0 hb⟩

end Coupled
end Hepta.Jet

