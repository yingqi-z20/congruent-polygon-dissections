module
public import Hepta.Outliers

@[expose] public section
noncomputable section
namespace Hepta.Mirror.Frame
open Complex Jet
open scoped ComplexConjugate

open Gr Finset
variable (F : Frame) {j k : ℕ}

open Num
variable {F} {n : ℕ}

theorem Out.mixed (h : F.Out j n) (he : ¬F.D.Sing (7*j)) : ¬ F.unified := by
  obtain ⟨b,hb⟩ := larger F.realizes
  have hc := ((F.D.spike hb F.fit rfl h.singular).resolve_left he).1
  rw [F.pop] at hc
  rw [F.common_iff]
  have := F.sizes
  cases b <;> omega

theorem Out.fails28 (h : F.Out j 28) : ¬ F.D.Sing (7*j) := by
  intro e
  have d := (at_dvd F.mpos).mpr (F.order42_of_seven h.singular h.nonmatch (h.mul7 e))
  rw [h.order] at d
  exact (by decide : ¬28 ∣ 42) d

theorem Out.seven_uniform (h : F.Out j n) (hu : F.unified) : F.D.agrees (7*j) :=
  h.mul7 (by_contra fun e => h.mixed e hu)

theorem Out.flip21 (h : F.Out j 42) (hu : F.unified) (i) : (F.u i^j)^21 = -1 := by
  have hd := (F.thirds (h.seven_uniform hu)).mpr hu
  rw [show 7*j*3=j*21 by omega] at hd
  have ht : ¬F.m ∣ j*21 := by rw [← at_dvd F.mpos,h.order];decide
  have he : (F.u i^j)^21 ≠ 1 := by
    intro hh
    rw [← pow_mul] at hh
    exact ht (F.period_iff.mpr fun l => by rw [← F.flat.mp hd l,F.flat.mp hd i,hh])
  have hw : (((F.u i^j)^21:Circle):ℂ)^2 = 1 := by
    rw [← Circle.coe_pow,← pow_mul,h.aligned,Circle.coe_one]
  apply Circle.ext
  rw [Circle.coe_neg,Circle.coe_one]
  exact (sq_eq_one_iff.mp hw).resolve_left (fun e => he (Circle.ext e))

theorem Out.mirror23 (h : F.Out j 42) (hu : F.unified) (b) :
    F.component (j*23) b = - F.component (j*2) b := by
  rw [component,component,← sum_neg_distrib]
  refine sum_congr rfl fun i _ => ?_
  split
  · rw [← Circle.coe_pow,← Circle.coe_pow,pow_mul,pow_mul,show 23=21+2 by decide,
      pow_add,h.flip21 hu,neg_one_mul,Circle.coe_neg]
  simp

theorem sep21_42 (h : F.has 21) (k : F.has 42) : False := by
  obtain ⟨a,ha⟩ := k.dvd
  rw [mul_comm] at ha
  have hu := F.uniform21 h
  have he := k.canon ha
  have ht := h.canon (k:=a*2) (by rw [ha,Nat.mul_assoc])
  have e := F.singular.mp (he.action (by decide : Nat.Coprime 23 42))
  rw [he.mirror23 hu,he.mirror23 hu] at e
  have hn : F.component (a*2) false ≠ F.component (a*2) true := mt F.eq_parts.mpr ht.nonmatch
  have eh := opposition (F.singular.mp ht.singular) e hn
  apply hn
  rcases F.common_iff.mp hu with h₀|h₀
  · rw [F.component_null h₀] at eh ⊢
    simpa using congrArg (starRingEnd ℂ) eh
  rw [F.component_null h₀]
  rwa [F.component_null h₀,map_zero] at eh

theorem sep21_28 (h : F.has 21) (k : F.has 28) : False := by
  obtain ⟨j,hj⟩ := k
  exact hj.mixed hj.fails28 (F.uniform21 h)

end Hepta.Mirror.Frame

