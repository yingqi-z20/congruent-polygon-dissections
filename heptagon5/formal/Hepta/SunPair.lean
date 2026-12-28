module
public import Hepta.SunTrack

@[expose] public section
noncomputable section
namespace Hepta.Mirror.Hub
open Complex Jet
open scoped ComplexConjugate

open Gr
variable {M : Hub} {j k : ℕ}

open Petal
open scoped Classical
variable {p : ℂ} (w : Germ M.L p) (g : Iso)

open Gap

open Mix Q42
open Filter hiding pi
open Real (pi)

variable {x y : ℝ}
open Mix.Play


open Sun
namespace Normal
variable (a : M.Normal x y) (hc : 0<M.c) (v : Germ M.L 1) {s : ℝ}


def lit (t : ℝ) := if tick t ^ M.h=1 then M.q v M.atRoot (tick t) false else 0

def dim (t : ℝ) := if tick t ^ M.h=1 then M.q v M.atRoot (tick (-t)) true else 0

def seen (t : ℝ) := if tick t ^ M.h=1 then M.occ v M.atRoot (tick t) else 0

include a in
theorem lines (t : ℝ) :
    lit v (t-x)+lit v (t+(1-y))+dim v (-t)=seen v t ∧
    dim v (-t-x)+dim v (-t+(1-y))+lit v t=seen v t := by
  unfold lit dim seen
  simp only [neg_neg,tick_add,tick_sub,tick_neg,tick_one,a.ha,a.hb,mul_pow,div_pow,inv_pow,
    M.roots.1,M.roots.2.1,one_div,inv_one,div_one,mul_one,inv_eq_one,inv_div,inv_mul_eq_div,
    div_inv_eq_mul]
  by_cases he : tick t ^ M.h=1
  · simp only [he,ite_true]
    constructor
    · simp [occ,a.mix,div_eq_mul_inv]
    rw [M.balance,a.mix]
    simp [mul_comm]
  simp [he]

theorem lit_point {t : ℝ} (ht : 0<lit v t+dim v t) :
    tick t ^ M.h=1 ∧ (tick t:ℂ)*((1-M.c:ℝ):ℂ)∈M.L.P := by
  by_cases he : tick t ^ M.h=1
  · refine ⟨he,?_⟩
    simp only [lit,dim,he,ite_true] at ht
    rcases Nat.eq_zero_or_pos (M.q v M.atRoot (tick t) false) with h|h
    · have hu := M.carries v M.atRoot (tick (-t)) true (by omega)
      rw [M.atRoot_apply,tick_neg,Circle.coe_inv,inv_eq_conj (Circle.norm_coe _)] at hu
      simpa using hu
    simpa [M.atRoot_apply] using M.carries v M.atRoot (tick t) false h
  simp [lit,dim,he] at ht

def path (hn : ¬M.E 64 0) (hs : M.Strip s) : Track M.h x (1-y) s where
  P := lit v
  N := dim v
  same he := by simp [lit,dim,tick_neg,he]
  px := by rw [a.ha];exact M.roots.1
  pb := by rw [a.steps.b_inv,inv_pow,M.roots.2.1,inv_one]
  rule t := by
    rw [(a.lines v t).1,(a.lines v t).2]
    unfold seen
    split <;> simp [M.occ_bound]
  quiet t ht := by
    rw [(a.lines v t).1] at ht
    unfold seen at ht
    split at ht
    · by_contra! h
      have h₁ := abs_lt.mp h.2
      have h₂ := M.occ_bound v M.atRoot (tick t)
      exact (M.upper_seed hc v).2 t h₁.1 h₁.2 h.1 (by omega)
    omega
  live _ ht := (lit_point v ht).1
  arc t ht := by
    have hh : 9<M.h := by have := M.six a.mix;have := M.nine;omega
    obtain ⟨hd,hw⟩ := lit_point v ht
    obtain ⟨n,he⟩ := hs.support hh hn hd rfl hw false (by simp)
    simp only [Bool.false_eq_true,ite_false,abs_lt] at he
    exact ⟨n,abs_lt.mpr ⟨by linarith,by linarith⟩⟩
  tag t ht he := by
    have hh : 9<M.h := by have := M.six a.mix;have := M.nine;omega
    obtain ⟨hd,hw⟩ := lit_point v ht
    have he' : M.Anchored (tick t) := by
      rcases he with rfl|rfl|rfl
      · exact .inl tick_zero
      · exact .inr (.inl (by rw [tick_neg,a.ha]))
      exact .inr (.inr a.steps.b_inv)
    obtain ⟨n,hz⟩ := hs.support hh hn hd rfl hw true (fun _ => he')
    simp only [ite_true,abs_lt] at hz
    exact ⟨n,abs_lt.mpr ⟨by linarith,by linarith⟩⟩


theorem start_neg (hn : ¬M.E 64 0) (hs : M.Strip s) :
    (a.path hc v hn hs).P (-x)=(a.peak hc v).q ⟨⟨-1,0⟩,false⟩ := by
  change lit v _=_
  simp [lit,tick_neg,a.ha,inv_pow,M.roots.1,peak,mixedOrbit,bearing]

theorem start_pos (hn : ¬M.E 64 0) (hs : M.Strip s) :
    (a.path hc v hn hs).P (1-y)=(a.peak hc v).q ⟨⟨0,-1⟩,false⟩ := by
  change lit v _=_
  simp [lit,a.steps.b_inv,inv_pow,M.roots.2.1,peak,mixedOrbit,bearing]

theorem start_zero (hn : ¬M.E 64 0) (hs : M.Strip s) :
    (a.path hc v hn hs).N 0=(a.peak hc v).q ⟨⟨0,0⟩,true⟩ := by
  change dim v _=_
  simp [dim,tick_zero,peak,mixedOrbit,bearing]

end Normal
end Hepta.Mirror.Hub

