module
public import Hepta.AngleIdentity

@[expose] public section
noncomputable section
namespace Hepta.Pencil
open Complex Jet
open scoped ComplexConjugate

open Module Function

variable {C A a z : ℂ} {m n u v w : Duo}

open Filter Topology

theorem zero_limit {f : ℂ → ℂ} (hc : Continuous f) (he : ∀ t, t≠0 → f t=0) : f 0=0 := by
  have ht : Tendsto f (𝓝[≠] 0) (𝓝 (f 0)) := hc.continuousAt.continuousWithinAt
  apply tendsto_nhds_unique ht
  exact tendsto_const_nhds.congr' (eventuallyEq_of_mem self_mem_nhdsWithin fun t h => (he t h).symm)

theorem zero_amp (hm : sliceDiff m≠0) (hn : sliceDiff n≠0) (hd : amp m ≠ amp n)
    {x : ℂ} (h : amp m * sliceDiff n * x = amp n * sliceDiff m * conj x) : x=0 := by
  by_contra hx
  apply hd
  have e : conj (sliceDiff m)*x = conj (sliceDiff n)*conj x := by
    apply mul_left_cancel₀ (mul_ne_zero hm hn)
    rw [amp,amp] at h
    linear_combination h
  have he := congrArg (starRingEnd ℂ) e
  rw [map_mul,map_mul,starRingEnd_self_apply,starRingEnd_self_apply,starRingEnd_self_apply] at he
  have hc : conj x ≠ 0 := by simpa using hx
  apply mul_right_cancel₀ (mul_ne_zero hx hc)
  rw [amp,amp,show sliceDiff m * conj (sliceDiff m) * (x * conj x) =
    conj (sliceDiff m)*x*(sliceDiff m * conj x) by ring,e,he]
  ring

theorem balance_limit (hm : sliceDiff m≠0) (hn : sliceDiff n≠0) (hd : amp m ≠ amp n)
    (h : ∀ z : ℂ, z≠0 → balance m n a C A z (direction a z)=0) :
    (a=0 ∧ A=conj A) ∨ (a≠0 ∧ A+conj C=0) := by
  by_cases ha : a=0
  · subst a
    let f := fun z => amp m*channel n z*(A-conj A) - amp n*channel m z*conj (A-conj A)
    have hf : ∀ z : ℂ, z≠0 → f z=0 := by
      intro z hz
      apply (mul_eq_zero.mp (show z*f z=0 from ?_)).resolve_left hz
      have he := h z hz
      simp only [f,balance,force,direction,duo_true,duo_false,map_sub,starRingEnd_self_apply,map_zero] at he ⊢
      linear_combination -he
    have he := zero_limit (f:=f) (by unfold f channel;fun_prop) hf
    simp only [f,channel,zero_mul,zero_add,add_zero,one_mul] at he
    exact .inl ⟨rfl,sub_eq_zero.mp (zero_amp hm hn hd (sub_eq_zero.mp he))⟩
  right
  refine ⟨ha,zero_amp hm hn hd ?_⟩
  have he := zero_limit (f:=fun z => balance m n a C A z (direction a z))
    (by simp only [balance,channel,force,direction,duo_true,duo_false];fun_prop) h
  simp only [balance,channel,force,direction,duo_true,duo_false,starRingEnd_self_apply] at he
  apply mul_left_cancel₀ ha
  rw [map_add,starRingEnd_self_apply]
  linear_combination -he

end Hepta.Pencil

