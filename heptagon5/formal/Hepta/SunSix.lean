module
public import Hepta.SunWeight

@[expose] public section
noncomputable section
namespace Hepta.Sun
open Complex
open scoped ComplexConjugate

open Real (pi)
open Q42 Gap Mix.Play


namespace Track
variable {h : ℕ} {x b s t u : ℝ} (D : Track h x b s)


structure Sixth (x b s : ℝ) : Prop where
  xl : 13/84<x
  xu : x<15/84
  bl : 27/84<b
  bu : b<29/84
  sl : b<s+1
  su : s+1<b+1/7

def Near (t : ℝ) (j : ℤ) := |t-j/6| < 4/84

namespace Sixth
variable (w : Sixth x b s)
include w

theorem sector {t : ℝ} (ht : 0<D.Q t) (hl : 0≤t) (hu : t<1) :
    (1/7≤t ∧ t≤b-1/7) ∨ t=b ∨ (b+1/7≤t ∧ t≤1-x-1/7) := by
  obtain ⟨hx,hx',hb,hb',hs,hs'⟩ := w
  obtain ⟨u,he,_,hu₁,hu₂⟩ := D.rep ht
  have eq : t=1+u := tick_unique hl hu (by linarith) (by linarith) (by rw [tick_add,tick_one,one_mul,he])
  obtain ⟨h₁,_,h₂⟩ := D.window ht
  have h₃ := (D.window (t:=t-1) (by rw [D.one];exact ht)).2.1
  rcases h₂ with hf|hf|hf
  · exact .inr (.inl hf)
  · left
    exact ⟨by rcases h₁ with hh|hh|hh <;> linarith,hf⟩
  right;right
  exact ⟨hf,by rcases h₃ with hh|hh|hh <;> linarith⟩

theorem right_edge {t : ℝ} (ht : 0<D.Q t) (hl : 23/84<t) :
    t=b ∨ b+1/7≤t := by
  rcases (D.window ht).2.2 with hf|hf|hf
  · exact .inl hf
  · linarith [w.bu]
  exact .inr hf

theorem last {t : ℝ} (ht : 0<D.Q t) (hl : b+1/7≤t) (hu : t≤1-x-1/7) :
    Near t 3 ∨ Near t 4 := by
  have ⟨hx,hx',hb,hb',_,_⟩ := w
  have hz : D.Q (t+b)=0 := by
    by_contra! hn
    have hp := Nat.pos_of_ne_zero hn
    by_cases he : t+b<1
    · rcases w.sector D hp (by linarith) he with h|h|h <;> linarith
    rcases w.sector D (t:=t+b-1) (by rw [D.one];exact hp) (by linarith) (by linarith)
      with h|h|h <;> linarith
  have he := D.sym t
  have hr : 0<D.Q (1+ -t) ∨ 0<D.Q (t-x) := by rw [D.plus];omega
  simp only [Near,Int.cast_ofNat,abs_lt]
  rcases hr with hr|hr
  · rcases w.right_edge D hr (by linarith) with hf|hf
    · right;constructor <;> linarith
    left;constructor <;> linarith
  rcases w.right_edge D hr (by linarith) with hf|hf
  · left;constructor <;> linarith
  right;constructor <;> linarith

theorem split (ht : 0<D.Q t) :
    ∃ u, tick t=tick u ∧ (Near u 1 ∨ Near u 2 ∨ Near u 3 ∨ Near u 4) := by
  obtain ⟨u,hl,hu,he⟩ := tick_in (tick t)
  have hv : 0<D.Q u := by rw [D.equal he];exact ht
  refine ⟨u,he.symm,?_⟩
  have ⟨hx,hx',hb,hb',_,_⟩ := w
  rcases w.sector D hv hl hu with hr|hr|hr
  · left;simp only [Near,Int.cast_one,abs_lt];constructor <;> linarith
  · right;left;simp only [Near,Int.cast_ofNat,abs_lt];constructor <;> linarith
  exact .inr (.inr (w.last D hv hr.1 hr.2))

end Sixth
end Track
end Hepta.Sun

