module
public import Hepta.SunPair

@[expose] public section
noncomputable section
namespace Hepta.Sun
open Complex
open scoped ComplexConjugate

open Real (pi)
open Q42 Gap Mix.Play


namespace Track
variable {h : ℕ} {x b s t u : ℝ} (D : Track h x b s)


structure Wide (x b s : ℝ) : Prop where
  low : 5/14<x
  mid : x<b
  high : b<3/7
  sl : -(1/7)<s
  su : s<1/7

theorem small (ht : -(1/7)<t) (hu : t<1/7) (hne : t≠0) : D.Q t=0 := by
  by_contra! hh
  have he := (D.gate (Nat.pos_of_ne_zero hh)).1.resolve_left hne
  exact (abs_lt.mpr ⟨ht,hu⟩).not_ge he

theorem one (t : ℝ) : D.Q (t-1)=D.Q t := by simpa using D.period t 1

theorem plus (t : ℝ) : D.Q (1+t)=D.Q t := by
  simpa [add_comm] using D.period (1+t) 1 |>.symm

namespace Wide
variable (w : Wide x b s)
include w

theorem ban (hl : b-1/7<t) (hu : t<1-x+1/7) : D.Q t=0 := by
  obtain ⟨hx,hb,hc,hs,hz⟩ := w
  by_contra! hh
  have hj := Nat.pos_of_ne_zero hh
  have hk : 0<D.Q (t-1) := by rw [D.one];exact hj
  rcases (D.window hj).2.2 with ht|ht|ht
  · obtain ⟨n,he⟩ := D.tag t hj (.inr (.inr ht))
    rw [abs_lt] at he
    have hn : 0<n := by exact_mod_cast (show (0:ℝ)<n by linarith)
    have hn' : n<1 := by exact_mod_cast (show (n:ℝ)<1 by linarith)
    omega
  · linarith
  rcases (D.window hk).2.1 with hv|hv|hv
  · obtain ⟨n,he⟩ := D.tag (t-1) hk (.inr (.inl hv))
    rw [abs_lt] at he
    have hn : -1<n := by exact_mod_cast (show (-1:ℝ)<n by linarith)
    have hn' : n<0 := by exact_mod_cast (show (n:ℝ)<0 by linarith)
    omega
  · linarith
  linarith

theorem cross (hl : 1/7≤t) (hu : t≤b-1/7) :
    D.Q t+D.Q (b-t)=D.Q (-t)+D.Q (t-x) := by
  have ⟨hx,hb,hc,_,_⟩ := w
  have hz : D.Q (t+b)=0 := w.ban D (by linarith) (by linarith)
  have hf : D.Q (-t-x)=0 := by
    rw [← D.plus]
    exact w.ban D (by linarith) (by linarith)
  have he := D.sym t
  rw [show -t+b=b-t by ring] at he
  omega

theorem bound (hl : 1/7≤t) (hu : t≤b-1/7) (hd : 0<D.Q t+D.Q (b-t)) : t≤x-1/7 := by
  have ⟨hx,hb,hc,_,_⟩ := w
  by_contra! he
  rw [w.cross D hl hu] at hd
  have hf : D.Q (-t)=0 := by
    rw [← D.plus]
    exact w.ban D (by linarith) (by linarith)
  have hz : D.Q (t-x)=0 := D.small (by linarith) (by linarith) (by linarith)
  omega

theorem step (hl : 1/7≤t) (hu : t≤b-1/7) (hd : 0<D.Q t+D.Q (b-t)) :
    let u := t+(b-x)
    1/7≤u ∧ u≤b-1/7 ∧ 0<D.Q u+D.Q (b-u) := by
  have hx := w.mid
  have he := w.bound D hl hu hd
  rw [w.cross D hl hu] at hd
  have hz := w.cross D (t:=x-t) (by linarith) (by linarith)
  rw [show -(x-t)=t-x by ring,show x-t-x=-t by ring,show b-(x-t)=t+(b-x) by ring] at hz
  dsimp only
  refine ⟨by linarith,by linarith,?_⟩
  rw [show b-(t+(b-x))=x-t by ring]
  omega

end Wide
end Track
end Hepta.Sun

