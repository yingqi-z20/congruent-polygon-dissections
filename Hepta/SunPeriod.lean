module
public import Hepta.SunPulse

@[expose] public section
noncomputable section
namespace Hepta.Sun
open Complex
open scoped ComplexConjugate

open Real (pi)
open Q42 Gap Mix.Play


namespace Track
variable {h : ℕ} {x b s t u : ℝ} (D : Track h x b s)


structure Twice (x b s : ℝ) : Prop where
  xl : 1/7<x
  xu : x<1/4
  diff : x≠1/6
  line : b=1/2-2*x
  left : -(3/14)<s+x
  right : s+x<0

namespace Twice
variable (z : Twice x b s)
include z

theorem blank (hl : 0<t) (hu : t<1/2) (hne : t≠x) : D.U t=0 := by
  obtain ⟨hx,hx',_,_,hs,hs'⟩ := z
  rw [U]
  suffices D.Q (t-x)=0 by simp [this]
  by_contra! hn
  have hd := Nat.pos_of_ne_zero hn
  obtain ⟨k,hk⟩ := D.arc _ hd
  rw [abs_lt] at hk
  have hi : -1<k := by exact_mod_cast (show (-1:ℝ)<k by linarith)
  have hj : k<1 := by exact_mod_cast (show (k:ℝ)<1 by linarith)
  rw [show k=0 by omega,Int.cast_zero] at hk
  have ht : 1/7≤t := by
    rcases (D.window hd).2.1 with he|he|he <;> linarith
  exact hn (D.small (by linarith) (by linarith) (sub_ne_zero.mpr hne))

theorem short : Function.Periodic D.pulse |1/2-3*x| := by
  have hp : Function.Periodic D.pulse (1/2-3*x) := D.subperiod z.line
  rcases le_total 0 (1/2-3*x) with he|he
  · rwa [abs_of_nonneg he]
  rw [abs_of_nonpos he]
  exact hp.neg

theorem low (hl : 0≤t) (hu : t < |1/2-3*x|) : D.pulse t≤0 := by
  have hx := z.xl
  have hx' := z.xu
  rcases hl.eq_or_lt with rfl|hl
  · simp [pulse]
  have ht : t<x ∧ t<1/2-x := by
    rcases lt_abs.mp hu with hu|hu <;> constructor <;> linarith
  have he := z.blank D hl (by linarith) ht.1.ne
  have hf := z.blank D (t:= -t+1/2) (by linarith) (by linarith) (by linarith)
  rw [pulse,wave,wave,he,hf]
  unfold U
  omega

theorem nonpos (t : ℝ) : D.pulse t≤0 := by
  let d := |1/2-3*x|
  have hd : 0<d := abs_pos.mpr (by intro he;exact z.diff (by linarith))
  let n := ⌊t/d⌋
  have hl : (n:ℝ)*d≤t := (le_div_iff₀ hd).mp (Int.floor_le _)
  have hu : t<((n:ℝ)+1)*d := (div_lt_iff₀ hd).mp (Int.lt_floor_add_one _)
  rw [← (z.short D).sub_zsmul_eq n,zsmul_eq_mul]
  apply z.low D
  · exact sub_nonneg.mpr hl
  change t-(n:ℝ)*d<d
  linarith

theorem stop (ht : 0<D.Q (-x)) : False := by
  have hx := z.xl
  have hx' := z.xu
  have hd := z.diff
  have hb := z.line
  have he := z.blank D (t:=2*x) (by linarith) (by linarith) (by linarith)
  have hf := z.blank D (t:=b) (by linarith) (by linarith) (by intro h;apply hd;linarith)
  have hg := z.blank D (t:= -x+1/2) (by linarith) (by linarith) (by linarith)
  have hh := z.nonpos D (-x)
  rw [pulse,neg_neg,wave,wave,hg] at hh
  have hr := D.sym x
  rw [show -x+b=b-x by ring] at hr
  rw [U,show 2*x-x=x by ring] at he
  rw [U] at hf
  unfold U at hh
  rw [sub_self] at hh hr
  omega

end Twice
end Track
end Hepta.Sun

