module
public import Hepta.SunCode
public import Hepta.MixRoute

@[expose] public section
noncomputable section
namespace Hepta.Sun
open Complex
open scoped ComplexConjugate

open Real (pi)
open Q42 Gap Mix.Play


variable {v : Params} {p : Row} {H : List Row}

theorem certified (h : Satisfies v H) {w : SumCode} (hw : certify H p w) : p.ok v := by
  by_contra hn
  refine Gap.reject (combine (h.cons (p:=contrary p) ?_) w) hw
  rcases p with ⟨a,b,c,d,e⟩
  cases e <;> simp [Row.ok,contrary,Row.eval] at hn ⊢
  · constructor <;> linarith
  by_contra! hh
  linarith [hn (by linarith)]

theorem several (h : Satisfies v H) {w : List SumCode} {t : List Row} (hw : many H t w) :
    Satisfies v t := by
  induction t generalizing w with
  | nil => simp [Satisfies]
  | cons p t ih =>
    cases w with
    | nil => simp [many] at hw
    | cons x xs =>
      rw [many,Bool.and_eq_true] at hw
      exact (ih hw.2).cons (certified h hw.1)

theorem exact_angle (h : Satisfies v H) {u w : SumCode} {q : Site} {k : ℤ}
    (hu : certify H (on q k) u) (hw : certify H (off q k) w) : coord v q=k := by
  have h₁ := (certified h hu).1
  have h₂ := (certified h hw).1
  simp [on,off,Row.eval] at h₁ h₂
  unfold coord
  linarith

theorem bound_eq {q : Site} {k : ℤ} (he : coord v q=k) :
    (on q k).ok v ∧ (off q k).ok v := by
  simp [on,off,Row.ok,Row.eval]
  unfold coord at he
  constructor <;> linarith

def Fits (v : Params) (u : Col) (k : ℤ) :=
    |14*(coord v (pole u)-v.s-k)|<(width u:ℝ)

theorem Fits.ends {u : Col} {k : ℤ} (h : Fits v u k) : (ge u k).ok v ∧ (le u k).ok v := by
  have ht := abs_lt.mp h
  unfold coord at ht
  simp [ge,le,Row.ok,Row.eval]
  repeat' first | constructor | linarith

theorem Fits.split {u : Col} {k : ℤ} (h : Fits v u k) (n : ℤ) :
    (le u n).ok v ∨ (ge u (n+1)).ok v := by
  rcases le_or_gt k n with he|he
  · left
    have h₁ := h.ends.2
    have hh : (k:ℝ)≤n := by exact_mod_cast he
    simp [le,Row.ok,Row.eval] at h₁ ⊢
    constructor <;> linarith
  right
  have h₁ := h.ends.1
  have hh : (n:ℝ)+1≤k := by exact_mod_cast he
  simp [ge,Row.ok,Row.eval] at h₁ ⊢
  constructor <;> linarith

end Hepta.Sun

