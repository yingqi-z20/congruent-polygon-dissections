module
public import Hepta.GapSound

@[expose] public section
noncomputable section
namespace Hepta.Gap
open Complex
open scoped ComplexConjugate

open Real (pi)
open Q42

structure Lamps where
  occ : Site → ℕ
  q : Col → ℕ
  root : occ origin=1
  cap : ∀ p, occ p≤1
  law : ∀ p b, occ p=q (source p b 0)+q (source p b 1)+q (source p b 2)

theorem home (u : Col) {i : ℕ} (hi : i<3) : source (u.arm i) u.b i=u := by
  rcases u with ⟨⟨x,y⟩,b⟩
  cases b <;> interval_cases i <;> simp [source,Col.arm,Site.go]

namespace Lamps
variable (D : Lamps)

theorem follows (u : Col) (hu : D.q u=1) (i : ℕ) (hi : i<3) : D.occ (u.arm i)=1 := by
  let p := u.arm i
  have ha := D.cap p
  have he := D.law p u.b
  have hh : D.q (source p u.b i)=1 := by unfold p;rw [home u hi,hu]
  change D.occ p=1
  interval_cases i <;> omega

theorem separate (u w : Col) (hu : D.q u=1) (hw : D.q w=1) (hb : u.b=w.b)
    (i j : ℕ) (hi : i<3) (hj : j<3) (hn : i≠j) : u.arm i ≠ w.arm j := by
  intro h
  let p := u.arm i
  have ha := D.cap p
  have he := D.law p u.b
  have h₀ : D.q (source p u.b i)=1 := by unfold p;rw [home u hi,hu]
  have h₁ : D.q (source p u.b j)=1 := by unfold p;rw [h,hb,home w hj,hw]
  interval_cases i <;> interval_cases j <;> omega

theorem split (p : Site) (hp : D.occ p=1) (b : Bool) :
    D.q (source p b 0)=1 ∨ D.q (source p b 1)=1 ∨ D.q (source p b 2)=1 := by
  have h := D.law p b
  omega

end Lamps

def ordered (v : Params) := 0<v.x ∧ 2*v.x<v.y ∧ 2*v.y<1+v.x ∧ 0<v.s ∧ v.s<2

theorem initial {v : Params} (ho : ordered v) : Satisfies v start := by
  rcases ho with ⟨h₁,h₂,h₃,h₄,h₅⟩
  intro r hr
  simp only [start,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl|rfl|rfl|rfl|rfl <;> simp [Row.ok,Row.eval] <;> constructor <;> linarith

theorem bands {v : Params} (ho : ordered v) (p : Site) (k : ℤ)
    (h : ∀ t, 0<t → t<1 → tick t=tick (coord v p) → v.s≤7*t ∧ 7*t≤v.s+5) :
    (low p k).ok v ∨ (high p k).ok v ∨ coord v p=k := by
  have ha := ho.2.2.2.1
  have hb := ho.2.2.2.2
  by_cases hl : 7*(coord v p-k)≤v.s-2
  · left
    simp [Row.ok,Row.eval,low]
    unfold coord at hl
    linarith
  by_cases hh : v.s≤7*(coord v p-k)
  · right;left
    simp [Row.ok,Row.eval,high]
    unfold coord at hh
    linarith
  right;right
  rcases lt_trichotomy (coord v p) (k:ℝ) with hx|hx|hx
  · have hv := h (coord v p-k+1) (by linarith) (by linarith)
      (by rw [tick_add,tick_one,mul_one,tick_sub,tick_iff.mpr ⟨k,rfl⟩,div_one])
    linarith
  · exact hx
  have hv := h (coord v p-k) (by linarith) (by linarith)
    (by rw [tick_sub,tick_iff.mpr ⟨k,rfl⟩,div_one])
  linarith

end Hepta.Gap

