module
public import Hepta.TipWorld

@[expose] public section
noncomputable section
namespace Hepta.Tip
open Complex
open scoped ComplexConjugate

open Real (pi)
open Q42 Gap Mix.Play Sun


namespace World
variable {A : Chart} (W : World A) {a b : Entry} {H : List Row} {i j : ℕ} {k n : ℤ}


theorem exact_site {v : Params} {p : Site} {T : List Row}
    (h : Satisfies v (on p k::off p k::T)) : coord v p=(k:ℝ) := by
  have h₁ := (h (on p k) (by simp)).1
  have h₂ := (h (off p k) (by simp)).1
  simp [on,off,Row.eval] at h₁ h₂
  unfold coord
  linarith

theorem collide (ha : W.active a) (hb : W.active b) (hg : a.g=b.g)
    (hh : tag a.u i=tag b.u j) (hi : i<3) (hj : j<3) (hne : i≠j)
    (hc : Satisfies W.v (meet a b i j k)) : False := by
  have he := exact_site hc
  let p := a.u.arm i
  have hr := (W.D a.g).cap p
  have hf := (W.D a.g).law p (tag a.u i)
  have h₀ : (W.D a.g).q (supply p (tag a.u i) i)=1 := by rw [home a.u hi];exact ha.2
  have h₁ : (W.D a.g).q (supply p (tag a.u i) j)=1 := by
    rw [W.same a.g ha.1 _ _ k he,hh,home b.u hj,hg];exact hb.2
  interval_cases i <;> interval_cases j <;> omega

theorem face (ha : W.active a) (hb : W.active b) (hx : a.u.b) (hy : b.u.b)
    (hc : Satisfies W.v (shade a b k n)) : False := by
  have hf := W.mirror _ ha.1 _ hb.1 _ _ _ (exact_site hc)
    (by simpa [← hx] using ha.2) (by simpa [← hy] using hb.2) n
  apply hf.not_ge
  have hl := (hc _ (List.getElem_mem (n:=2) (by simp [shade]))).1
  have hu := (hc _ (List.getElem_mem (n:=3) (by simp [shade]))).1
  simp [shade,line,Row.eval] at hl hu
  unfold angle coord
  rw [abs_le];constructor <;> linarith

theorem long (ha : W.active a) (hb : W.active b) (hg : a.g=b.g)
    (hx : a.u.b=false) (hy : b.u.b=false)
    (hc : Satisfies W.v (Tip.span a b k n)) : False := by
  have hf := W.span a.g ha.1 a.u.pt b.u.pt
    (by simpa [← hx] using ha.2) (by rw [hg];simpa [← hy] using hb.2) k n
  have hl := (hc _ (List.getElem_mem (n:=0) (by simp [Tip.span]))).2 rfl
  have hu := (hc _ (List.getElem_mem (n:=1) (by simp [Tip.span]))).2 rfl
  have hw := (hc _ (List.getElem_mem (n:=2) (by simp [Tip.span]))).2 rfl
  simp [Tip.span,line,Sun.diff,Row.eval] at hl hu hw
  unfold coord at hf
  linarith [hf (by linarith) (by linarith)]

theorem short (ha : W.active a) (hm : A.m=3) (hx : a.u.b=false)
    (hc : Satisfies W.v (Tip.edge a n)) : False := by
  apply W.edge hm _ ha.1 a.u.pt (by simpa [← hx] using ha.2) n
  have hl := (hc _ (List.getElem_mem (n:=0) (by simp [Tip.edge]))).2 rfl
  have hu := (hc _ (List.getElem_mem (n:=1) (by simp [Tip.edge]))).2 rfl
  simp [Tip.edge,line,Row.eval] at hl hu
  unfold coord
  constructor <;> linarith

end World
end Hepta.Tip

