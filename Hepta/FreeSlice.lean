module
public import Hepta.ProgressFirst

@[expose] public section
noncomputable section
namespace Hepta.Mirror.Hub
open Complex Jet
open scoped ComplexConjugate

open Gr Finset
variable (M : Hub) {j k : ℕ}

open Petal
open scoped Classical
variable {p : ℂ} (w : Germ M.L p) (g : Iso)

theorem slice_mod (j : ℕ) (b : Bool) :
    M.slice w g (j%M.h) b = M.slice w g j b := by
  unfold slice
  change (∑ x : Cycle M.h, _)=∑ x : Cycle M.h, _
  refine sum_congr rfl fun x _ => ?_
  have he : (x.val:ℂ)^M.h=1 := by rw [← Circle.coe_pow,x.property,Circle.coe_one]
  rw [pow_mod_eq he]

def Flat (j : ℕ) (a : ℂ) :=
  ∀ p (w : Germ M.L p) g, M.slice w g j true = a * M.slice w g j false

theorem flat_on_band {a : ℂ} (h : M.Flat j a) :
    M.band w g j true = a*M.band w g j false := by
  apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr M.F.hpos.ne' : (M.h:ℂ)≠0)
  rw [mul_left_comm (M.h:ℂ) a,← M.sweep,← M.sweep,mul_sum]
  exact sum_congr rfl fun x _ => by rw [h _ w,mul_left_comm]

theorem flat_signal {a : ℂ} (h : M.Flat j a) (hs : M.Signal M.charts j) :
    -M.ratio j=a := by
  obtain ⟨f,v,r,hv,_,hn,hf,_⟩ := hs.solution
  have he : pick j f true=a*pick j f false := by
    clear * - hf h
    unfold charts at hf
    induction hf using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨p,w,g,rfl⟩ := hx
      rw [M.pick_chart,M.pick_chart,M.flat_on_band _ _ h]
    | zero => simp
    | add x y _ _ hx hy => simp only [map_add,Pi.add_apply,hx,hy,mul_add]
    | smul t x _ hx => simp only [map_smul,Pi.smul_apply,smul_eq_mul,hx]; ring
  rw [M.reflected hs.triangle (hv.zero j)] at he
  exact mul_right_cancel₀ hn he

theorem free_slice : ∃ j, M.F.D.agrees j ∧ ∀ a : ℂ, ¬M.Flat j a := by
  obtain ⟨j,k,hj,hk,hm,hu⟩ := M.pair_signals M.chart_mem
  refine ⟨j,hj.triangle,fun a h => hu ?_⟩
  have hf : M.Flat k a := by
    intro p w g
    rw [← M.slice_mod w g k,← M.slice_mod w g k,← hm,M.slice_mod,M.slice_mod,h _ w]
  have he := neg_injective ((M.flat_signal h hj).trans (M.flat_signal hf hk).symm)
  cases e : M.rev
  · simpa [ratio,e] using he
  simp [ratio,e] at he
  rw [he]

end Hepta.Mirror.Hub
