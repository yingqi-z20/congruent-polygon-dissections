module
public import Hepta.ThreeWeights

@[expose] public section
noncomputable section
namespace Hepta.Mirror.Frame
open Complex Jet
open scoped ComplexConjugate

open Gr Finset
variable (F : Frame) {j k : ℕ}

open Pencil

variable {s : ℕ} {u w y : ℕ → Duo}

def delta (s p q : ℕ) := F.slice s p q false - F.slice s p q true

theorem delta_sum (s p q) :
    F.delta s p q = ∑ i, (F.v s i:ℂ)*(F.t i^p * conj (F.t i)^q) := by
  rw [delta,slice,slice,← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  cases hr : (F.P i).rev <;> simp [v,phase,u,Placement.alignedU,hr] <;> ring

theorem delta_zero : F.delta s 0 0=0 ↔ F.D.agrees s := by
  rw [delta,F.slice_zero,F.slice_zero,sub_eq_zero,F.eq_parts]

theorem signed_mean (ha : F.D.agrees s) : ∑ i, (F.v s i:ℂ)=0 := by
  simpa [F.delta_sum] using F.delta_zero.mpr ha

theorem first_term (s p q a) :
    F.beam s p q 1 0 a false - F.beam s p q 1 0 a true = F.delta s p q * a false := by
  simp only [delta,beam_apply]
  ring

theorem base_kernel (hn : ¬F.D.agrees s) (a) (ha : F.beam s 0 0 1 0 a=0) : a=0 := by
  have e := F.first_term s 0 0 a
  rw [ha,Pi.zero_apply,Pi.zero_apply,sub_zero,eq_comm,mul_eq_zero] at e
  have h := e.resolve_left (mt F.delta_zero.mp hn)
  have hh := congrFun ha false
  simp [beam_apply,h,gate] at hh
  funext b
  cases b <;> assumption

theorem start (hh : 6 < F.h) (ha : F.D.agrees s) (hf : F.Full s) :
    ∃ x y : ℂ, F.delta (s-1) 0 0*x + F.delta s 0 1 = 0 ∧
      F.delta (s+1) 0 0*y + F.delta s 1 0 = 0 ∧
      F.delta (s-1) 1 0*x + F.delta (s+1) 0 1*y + F.delta s 1 1 = 0 := by
  obtain ⟨a,hn,h⟩ := hf 0
  have hu : a.1 false ≠ 0 := by
    intro e
    have hu := h.angular
    simp only [beam_apply,e,gate,pow_zero,mul_one,mul_zero,zero_mul,add_zero,zero_add,one_mul] at hu
    have hv : a.1=0 := by funext b;cases b <;> assumption
    have hm := h.before
    have hp := h.after
    rw [hv,map_zero,add_zero] at hm hp
    have hw := F.away hh ha
    have ht := F.base_kernel (s:=s-1) (fun hs => F.gap hh hs (by decide : 0<1)
      (by decide) (by rwa [show s-1+1=s by omega])) _ hm
    have hk := F.base_kernel (F.gap hh ha (by decide : 0<1) (by decide)) _ hp
    exact hn (Prod.ext hv (Prod.ext ht hk))
  refine ⟨a.2.1 false / a.1 false,a.2.2 false / a.1 false,?_,?_,?_⟩
  · have he := congrArg sliceDiff h.before
    simp only [map_add,map_zero,sliceDiff_apply,F.first_term] at he
    field_simp
    linear_combination he
  · have he := congrArg sliceDiff h.after
    simp only [map_add,map_zero,sliceDiff_apply,F.first_term] at he
    field_simp
    linear_combination he
  have he := h.second
  simp only [bend,map_add,sliceDiff_apply,F.first_term] at he
  field_simp
  linear_combination he

end Hepta.Mirror.Frame

