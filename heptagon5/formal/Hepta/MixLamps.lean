module
public import Hepta.MixSound

@[expose] public section
noncomputable section
namespace Hepta.Mix.Play
open Complex
open scoped ComplexConjugate

open Real (pi)
open Q42 Gap

structure Lamps where
  occ : Site → ℕ
  q : Col → ℕ
  root : occ origin=1
  cap : ∀ p, occ p≤1
  law : ∀ p b, occ p=q (supply p b 0)+q (supply p b 1)+q (supply p b 2)

theorem home (u : Col) {i : ℕ} (hi : i<3) : supply (u.arm i) (tag u i) i=u := by
  rcases u with ⟨⟨x,y⟩,b⟩
  cases b <;> interval_cases i <;> simp [supply,tag,Col.arm,Site.go]

namespace Lamps
variable (D : Lamps)

theorem follows (u : Col) (hu : D.q u=1) (i : ℕ) (hi : i<3) : D.occ (u.arm i)=1 := by
  let p := u.arm i
  have ha := D.cap p
  have he := D.law p (tag u i)
  have hh : D.q (supply p (tag u i) i)=1 := by unfold p;rw [home u hi,hu]
  change D.occ p=1
  interval_cases i <;> omega

theorem separate (u w : Col) (hu : D.q u=1) (hw : D.q w=1) 
    (i j : ℕ) (hi : i<3) (hj : j<3) (hn : i≠j) (hb : tag u i=tag w j) : u.arm i ≠ w.arm j := by
  intro h
  let p := u.arm i
  have ha := D.cap p
  have he := D.law p (tag u i)
  have h₀ : D.q (supply p (tag u i) i)=1 := by unfold p;rw [home u hi,hu]
  have h₁ : D.q (supply p (tag u i) j)=1 := by unfold p;rw [h,hb,home w hj,hw]
  interval_cases i <;> interval_cases j <;> omega

theorem split (p : Site) (hp : D.occ p=1) (b : Bool) :
    D.q (supply p b 0)=1 ∨ D.q (supply p b 1)=1 ∨ D.q (supply p b 2)=1 := by
  have h := D.law p b
  omega

end Lamps


def ordered (v : Params) := 0<v.x ∧ v.x<v.y ∧ v.x+v.y<1

theorem initial {v : Params} (ho : ordered v) : Satisfies v start := by
  rcases ho with ⟨h₁,h₂,h₃⟩
  intro r hr
  simp only [start,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl|rfl|rfl <;> simp [Row.ok,Row.eval] <;> constructor <;> linarith

theorem bands {v : Params} (p : Site) (k : ℤ) (w : Request)
    (h : ∀ t : ℝ, -(w.B:ℝ)/224<t → t<w.F/224 → tick t=tick (coord v p) → t=0) :
    (lower w p k).ok v ∨ (upper w p k).ok v ∨ (w.B≠0 ∧ w.F≠0 ∧ coord v p=k) := by
  by_cases hl : 224*(coord v p-k)≤-(w.B:ℝ)
  · left
    simp [Row.ok,Row.eval,lower]
    unfold coord at hl
    linarith
  by_cases hh : (w.F:ℝ)≤224*(coord v p-k)
  · right;left
    simp [Row.ok,Row.eval,upper]
    unfold coord at hh
    linarith
  have he := h (coord v p-k) (by linarith) (by linarith)
    (by rw [tick_sub,tick_iff.mpr ⟨k,rfl⟩,div_one])
  right;right
  refine ⟨fun ha => ?_,fun ha => ?_,sub_eq_zero.mp he⟩
  · rw [ha,Nat.cast_zero] at hl
    linarith
  rw [ha,Nat.cast_zero] at hh
  linarith

end Hepta.Mix.Play

