module
public import Hepta.SunSixEnd

@[expose] public section
noncomputable section
namespace Hepta.Sun
open Complex
open scoped ComplexConjugate

open Real (pi)
open Q42 Gap Mix.Play


namespace Track
variable {h : ℕ} {x b s t u : ℝ} (D : Track h x b s)


def U (t : ℝ) : ℤ := D.Q (t-x)

def wave (t : ℝ) := D.U t-D.U (t+1/2)

def pulse (t : ℝ) := D.wave t-D.wave (-t)

theorem antiphase (t : ℝ) : D.wave (t+1/2)= -D.wave t := by
  have he : D.U (t+1/2+1/2)=D.U t := by
    rw [U,U,show t+1/2+1/2-x=1+(t-x) by ring,D.plus]
  rw [wave,he,wave]
  ring

theorem backwards (t : ℝ) : D.wave (t-1/2)= -D.wave t := by
  simpa using congrArg Neg.neg (D.antiphase (t-1/2)).symm

theorem antipulse (t : ℝ) : D.pulse (t+1/2)= -D.pulse t := by
  rw [pulse,pulse,D.antiphase,show -(t+1/2)= -t-1/2 by ring,D.backwards];ring

variable (hb : b=1/2-2*x)
include hb

theorem beat (t : ℝ) :
    D.U t+D.U (t-x+1/2)-D.U (t+x)=D.U (-t)+D.U (-t-x+1/2)-D.U (-t+x) := by
  unfold U
  rw [show t-x+1/2-x=t+b by linarith,show -t-x+1/2-x= -t+b by linarith,
    add_sub_cancel_right,add_sub_cancel_right]
  have he := D.sym t
  omega

theorem echo (t : ℝ) :
    D.wave t-D.wave (t-x)-D.wave (t+x)=D.wave (-t)-D.wave (-t-x)-D.wave (-t+x) := by
  have hp (u : ℝ) : D.U u+D.U (u-x+1/2)-D.U (u+x)-
      (D.U (u+1/2)+D.U (u+1/2-x+1/2)-D.U (u+1/2+x)) =
      D.wave u-D.wave (u-x)-D.wave (u+x) := by
    rw [show u+1/2-x+1/2=u-x+1/2+1/2 by ring,show u+1/2+x=u+x+1/2 by ring]
    have he := D.antiphase (u-x)
    unfold wave at he ⊢
    omega
  rw [← hp t,← hp (-t),D.beat hb t,show -t+1/2= -(t-1/2) by ring,← D.beat hb (t-1/2)]
  have he (u : ℝ) : D.U (u-1/2)=D.U (u+1/2) := by
    simp only [U,show u-1/2-x=u+1/2-x-1 by ring,D.one]
  rw [he t,show t-1/2+x=t+x-1/2 by ring,he,
    show t-1/2-x+1/2=t-x+1/2-1/2 by ring,he]
  congr 3 <;> ring_nf

theorem recoil (t : ℝ) : D.pulse t=D.pulse (t-x)+D.pulse (t+x) := by
  have he := D.echo hb t
  unfold pulse
  rw [show -(t-x)= -t+x by ring,show -(t+x)= -t-x by ring]
  omega

theorem triple (t : ℝ) : D.pulse (t+3*x)= -D.pulse t := by
  have he := D.recoil hb (t+x)
  have hf := D.recoil hb (t+2*x)
  rw [add_sub_cancel_right,show t+x+x=t+2*x by ring] at he
  rw [show t+2*x-x=t+x by ring,show t+2*x+x=t+3*x by ring] at hf
  omega

theorem subperiod (t : ℝ) : D.pulse (t+(1/2-3*x))=D.pulse t := by
  have he := D.triple hb (t+(1/2-3*x))
  rw [show t+(1/2-3*x)+3*x=t+1/2 by ring,D.antipulse] at he
  omega

end Track
end Hepta.Sun

