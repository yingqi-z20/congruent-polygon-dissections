module
public import Hepta.SunDrift

@[expose] public section
noncomputable section
namespace Hepta.Sun
open Complex
open scoped ComplexConjugate

open Real (pi)
open Q42 Gap Mix.Play


namespace Track
variable {h : ℕ} {x b s t u : ℝ} (D : Track h x b s)


open Finset

def mass (d : Circle) : ℝ := D.Q (val d)

theorem mass_tick (t : ℝ) : D.mass (tick t)=(D.Q t:ℝ) := by
  unfold mass
  rw [D.equal (u:=t) (val_range _).2.2]

def net (d : Circle) := D.mass (d/tick x)+D.mass (d*tick b)-D.mass d

theorem reflection (d : Circle) : D.net d=D.net d⁻¹ := by
  obtain ⟨t,_,_,rfl⟩ := tick_in d
  unfold net
  rw [← tick_neg,← tick_sub,← tick_add,← tick_sub,← tick_add]
  simp only [D.mass_tick]
  have ht : (D.Q (t-x):ℝ)+D.Q (t+b)+D.Q (-t)=D.Q (-t-x)+(D.Q (-t+b):ℝ)+D.Q t := by
    exact_mod_cast D.sym t
  linarith

def test (x b : ℝ) (f : Circle → ℝ) (d : Circle) :=
  f (d*tick x)+f (d/tick b)-f d

theorem test_tick (f : Circle → ℝ) (t : ℝ) :
    test x b f (tick t)=f (tick (t+x))+f (tick (t-b))-f (tick t) := by
  rw [test,tick_add,tick_sub]

variable [NeZero h]

theorem move (f : Circle → ℝ) {a : Circle} (ha : a^h=1) :
    ∑ d : Cycle h, D.mass (d.val/a)*f d.val = ∑ d : Cycle h, D.mass d.val*f (d.val*a) := by
  conv_lhs => rw [← Equiv.sum_comp (Equiv.mulRight (⟨a,ha⟩ : Cycle h))]
  exact sum_congr rfl fun d _ => by rw [Equiv.coe_mulRight,Subgroup.coe_mul];simp

theorem integrate (f : Circle → ℝ) (hf : ∀ d, f d⁻¹= -f d) :
    ∑ d : Cycle h, D.mass d.val * test x b f d.val = 0 := by
  have hz : ∑ d : Cycle h, D.net d.val*f d.val = -∑ d : Cycle h, D.net d.val*f d.val := by
    conv_lhs => rw [← Equiv.sum_comp (Equiv.inv (Cycle h))]
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun d _ => ?_
    change D.net d.val⁻¹ * f d.val⁻¹=_
    rw [← D.reflection,hf,mul_neg]
  have hm : (∑ d : Cycle h, D.net d.val*f d.val)=0 := by linarith
  have hb := D.move f (a:=(tick b)⁻¹) (by rw [inv_pow,D.pb,inv_one])
  simp only [div_inv_eq_mul,← div_eq_mul_inv] at hb
  simp only [net,sub_mul,add_mul,sum_sub_distrib,sum_add_distrib,D.move f D.px,hb] at hm
  simpa only [test,mul_sub,mul_add,sum_sub_distrib,sum_add_distrib] using hm

theorem impossible (f : Circle → ℝ) (hf : ∀ d, f d⁻¹= -f d)
    (hn : ∀ t, 0<D.Q t → 0≤test x b f (tick t))
    (ht : 0<D.Q t) (hp : 0<test x b f (tick t)) : False := by
  have hh (d : Cycle h) (_ : d∈univ) : 0≤D.mass d.val * test x b f d.val := by
    obtain ⟨u,_,_,hu⟩ := tick_in d.val
    rw [← hu,D.mass_tick]
    rcases Nat.eq_zero_or_pos (D.Q u) with e|e
    · simp [e]
    exact mul_nonneg (Nat.cast_nonneg _) (hn u e)
  let d : Cycle h := ⟨tick t,D.live t ht⟩
  have he : 0<D.mass d.val * test x b f d.val := by
    apply mul_pos _ hp
    rw [show d.val=tick t by rfl,D.mass_tick]
    exact_mod_cast ht
  exact (sum_pos' hh ⟨d,mem_univ d,he⟩).ne' (D.integrate f hf)

end Track
end Hepta.Sun

