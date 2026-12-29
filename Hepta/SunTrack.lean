module
public import Hepta.SunResult

@[expose] public section
noncomputable section
namespace Hepta.Sun
open Complex
open scoped ComplexConjugate

open Real (pi)
open Q42 Gap Mix.Play


/-- The two columns on the circle in turns, with the reverse column pulled back by reflection. -/
structure Track (h : ℕ) (x b s : ℝ) where
  P : ℝ → ℕ
  N : ℝ → ℕ
  same : ∀ {t u}, tick t=tick u → P t=P u ∧ N t=N u
  px : tick x ^ h=1
  pb : tick b ^ h=1
  rule : ∀ t, P (t-x)+P (t+b)+N (-t)=N (-t-x)+N (-t+b)+P t ∧
    P (t-x)+P (t+b)+N (-t) ≤ 1
  quiet : ∀ t, 0<P (t-x)+P (t+b)+N (-t) → t=0 ∨ 1/7≤|t|
  live : ∀ t, 0<P t+N t → tick t ^ h=1
  arc : ∀ t, 0<P t+N t → ∃ n : ℤ, |t-s-n|<2/7
  tag : ∀ t, 0<P t+N t → (t=0 ∨ t=-x ∨ t=b) → ∃ n : ℤ, |t-s-n|<3/14

namespace Track
variable {h : ℕ} {x b s t u : ℝ} (D : Track h x b s)

def Q (t : ℝ) := D.P t+D.N t

theorem equal (he : tick t=tick u) : D.Q t=D.Q u := by
  rw [Q,Q,(D.same he).1,(D.same he).2]

theorem period (t : ℝ) (n : ℤ) : D.Q (t-n)=D.Q t := by
  apply D.equal
  rw [tick_sub,(tick_iff (x:=(n:ℝ))).mpr ⟨n,rfl⟩,div_one]

theorem rep (ht : 0<D.Q t) :
    ∃ u, tick t=tick u ∧ 0<D.Q u ∧ s-2/7<u ∧ u<s+2/7 := by
  obtain ⟨n,hz⟩ := D.arc t ht
  rw [abs_lt] at hz
  refine ⟨t-n,?_,by rw [D.period];exact ht,by linarith,by linarith⟩
  rw [tick_sub,(tick_iff (x:=(n:ℝ))).mpr ⟨n,rfl⟩,div_one]

theorem sym (t : ℝ) :
    D.Q (t-x)+D.Q (t+b)+D.Q (-t) = D.Q (-t-x)+D.Q (-t+b)+D.Q t := by
  have ht := (D.rule t).1
  have hu := (D.rule (-t)).1
  rw [neg_neg] at hu
  unfold Q
  omega

def Open (t : ℝ) := t=0 ∨ 1/7≤|t|

theorem gate (ht : 0<D.Q t) : Open t ∧ Open (t+x) ∧ Open (t-b) := by
  have hn (u : ℝ) (hz : 0<D.P (-u-x)+D.P (-u+b)+D.N (- -u)) : Open u := by
    simpa [Open] using D.quiet (-u) hz
  unfold Q at ht
  rcases Nat.eq_zero_or_pos (D.P t) with hp|hp
  · refine ⟨hn t (by rw [neg_neg];omega),hn (t+x) ?_,hn (t-b) ?_⟩
    · rw [(D.rule _).1,neg_neg,add_sub_cancel_right];omega
    rw [(D.rule _).1,neg_neg,sub_add_cancel];omega
  refine ⟨D.quiet t (by rw [(D.rule t).1];omega),D.quiet (t+x) ?_,D.quiet (t-b) ?_⟩
  · rw [add_sub_cancel_right];omega
  rw [sub_add_cancel];omega

theorem window (ht : 0<D.Q t) :
    (t=0 ∨ t≤ -(1/7) ∨ 1/7≤t) ∧
    (t=-x ∨ t≤ -x-1/7 ∨ -x+1/7≤t) ∧
    (t=b ∨ t≤b-1/7 ∨ b+1/7≤t) := by
  obtain ⟨hf,hg,hk⟩ := D.gate ht
  simp only [Open,le_abs] at hf hg hk
  refine ⟨?_,?_,?_⟩
  · rcases hf with e|e|e <;> solve | left;linarith | right;left;linarith | right;right;linarith
  · rcases hg with e|e|e <;> solve | left;linarith | right;left;linarith | right;right;linarith
  rcases hk with e|e|e <;> solve | left;linarith | right;left;linarith | right;right;linarith

end Track
end Hepta.Sun

