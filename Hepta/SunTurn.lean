module
public import Hepta.SunPeriod

@[expose] public section
noncomputable section
namespace Hepta.Sun
open Complex
open scoped ComplexConjugate

open Real (pi)
open Q42 Gap Mix.Play


namespace Track
variable {h : ℕ} {x b s t u : ℝ} (D : Track h x b s)


def reverse : Track h b x (-1-s) where
  P t := D.P (-t)
  N t := D.N (-t)
  same he := D.same (by rw [tick_neg,tick_neg,he])
  px := D.pb
  pb := D.px
  rule t := by
    have h₀ := D.rule (-t)
    rw [show -(t-b)= -t+b by ring,show -(t+x)= -t-x by ring,
      show -(-t-b)= - -t+b by ring,show -(-t+x)= - -t-x by ring]
    omega
  quiet t he := by
    rw [show -(t-b)= -t+b by ring,show -(t+x)= -t-x by ring,
      add_comm (D.P _) (D.P _)] at he
    simpa using D.quiet (-t) he
  live t he := by simpa [tick_neg,inv_pow] using D.live _ he
  arc t ht := by
    obtain ⟨n,hn⟩ := D.arc _ ht
    refine ⟨1-n,?_⟩
    push_cast
    rwa [show t-(-1-s)-(1-n)= -(-t-s-n) by ring,abs_neg]
  tag t ht hh := by
    have hm : -t=0 ∨ -t=-x ∨ -t=b := by rcases hh with rfl|rfl|rfl <;> simp
    obtain ⟨n,hn⟩ := D.tag _ ht hm
    refine ⟨1-n,?_⟩
    push_cast
    rwa [show t-(-1-s)-(1-n)= -(-t-s-n) by ring,abs_neg]

theorem flip (t : ℝ) : D.reverse.Q (-t)=D.Q t := by simp [Q,reverse]

end Track
end Hepta.Sun

