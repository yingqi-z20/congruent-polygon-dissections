module
public import Hepta.SunTurn

@[expose] public section
noncomputable section
namespace Hepta.Mirror.Hub
open Complex Jet
open scoped ComplexConjugate

open Gr
variable {M : Hub} {j k : ℕ}

open Petal
open scoped Classical
variable {p : ℂ} (w : Germ M.L p) (g : Iso)

open Gap

open Mix Q42
open Filter hiding pi
open Real (pi)

variable {x y : ℝ}
open Mix.Play


open Sun
namespace Normal
variable (a : M.Normal x y) (hc : 0<M.c) (v : Germ M.L 1) {s : ℝ}


include a in
theorem nonres (i j k : ℤ) (hf : ¬6∣i-j) : i*x+j*y≠(k:ℝ) :=
  a.avoid profile (by simp [profile]) ⟨i,j⟩ (.inl hf) k

theorem only_half (hn : ¬M.E 64 0) :
    x+y=1/2 ∧ 1/7<x ∧ x<1/6 ∧
    ∃ s, M.Strip s ∧ 2*x-2/7<s ∧ s+x<3/14 ∧ (a.peak hc v).q ⟨⟨-1,0⟩,false⟩=1 := by
  obtain ⟨s,hs,hd⟩ := a.extracted hc v hn
  let D := a.path hc v hn hs
  have hh := a.bounded
  have hx₀ := a.xp
  have nx : x≠1/7 := by
    intro e
    apply a.nonres 7 0 1 (by decide)
    push_cast;linarith
  have ny : 1-y≠1/7 := by
    intro e
    apply a.nonres 0 7 6 (by decide)
    push_cast;linarith
  rcases hd with h|h|h|h|h
  · obtain ⟨hx,hy,hl,hu,hq⟩ := h
    have hw : Track.Wide x (1-y) s := ⟨hx,by linarith,by linarith,hl,hu⟩
    have he : D.N 0=1 := (a.start_zero hc v hn hs).trans hq
    exact False.elim (hw.stop D (by unfold Track.Q;omega))
  · obtain ⟨hx,hx',hy,hy',hl,hu,hq⟩ := h
    have hw : Track.Sixth x (1-y) s :=
      ⟨hx,hx',by linarith,by linarith,by linarith,by linarith⟩
    have he : D.P (1-y)=1 := (a.start_pos hc v hn hs).trans hq
    have hf : 2*x-(1-y)≠0 := by
      intro e
      apply a.nonres 2 1 1 (by decide)
      push_cast;linarith
    exact False.elim (hw.stop D hf (by unfold Track.Q;omega))
  · obtain ⟨he,hx,hx',hl,hu,hq⟩ := h
    refine ⟨he,hx.lt_of_ne (Ne.symm nx),hx'.lt_of_ne ?_,s,hs,hl,hu,hq⟩
    intro e
    apply a.nonres 2 (-1) 0 (by decide)
    push_cast;linarith
  · obtain ⟨ht,hx,_,hl,hu,hq⟩ := h
    have hw : Track.Twice x (1-y) s := ⟨hx.lt_of_ne (Ne.symm nx),by linarith,
      by intro e;linarith,by linarith,hl,hu⟩
    have he : D.P (-x)=1 := (a.start_neg hc v hn hs).trans hq
    exact False.elim (hw.stop D (by unfold Track.Q;omega))
  obtain ⟨ht,_,hy,hl,hu,hq⟩ := h
  have hw : Track.Twice (1-y) x (-1-s) :=
    ⟨lt_of_le_of_ne (by linarith) (Ne.symm ny),by linarith,by intro e;linarith,
      by linarith,by linarith,by linarith⟩
  have he : D.P (1-y)=1 := (a.start_pos hc v hn hs).trans hq
  exact False.elim (hw.stop D.reverse (by rw [D.flip];unfold Track.Q;omega))

include a hc in
theorem half_or_narrow :
    (x+y=1/2 ∧ 1/7<x ∧ x<1/6 ∧ ¬M.E 64 0 ∧
      ∃ s, M.Strip s ∧ 2*x-2/7<s ∧ s+x<3/14) ∨
    (x<1/21 ∧ 4/5<y ∧ (x=5*y-4 ∨ y=5/6)) := by
  rcases a.sun_cases hc with hn|hn
  · obtain ⟨v⟩ := Germ.exists_germ M.L (p:=1) (subset_convexHull ℝ _ (show (1:ℂ)^7=1^7 by rfl))
    obtain ⟨he,hx,hy,s,hs,hl,hu,_⟩ := a.only_half hc v hn
    exact .inl ⟨he,hx,hy,hn,s,hs,hl,hu⟩
  exact .inr hn

end Normal
end Hepta.Mirror.Hub

