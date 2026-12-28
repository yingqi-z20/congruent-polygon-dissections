module
public import Hepta.MixRemaining
public import Hepta.MixHalfData

@[expose] public section
noncomputable section
namespace Hepta.Mirror.Hub.Normal
open Complex Jet
open scoped ComplexConjugate

open Gr Finset
variable {M : Hub} {j k : ℕ}

open Petal
open scoped Classical
variable {p : ℂ} (w : Germ M.L p) (g : Iso)

open Gap

open Mix Q42
open Filter hiding pi
open Real (pi)

variable {x y : ℝ}

open Play
variable (a : M.Normal x y)
include a


theorem half_angle (he : x+y=1/2) (hl : 5/56≤x) (hu : x≤3/28)
    (v : Site) (hv : v∈halfHoles) :
    ∃ t : ℝ, 0<t ∧ t<2/7 ∧ tick t=M.bearing v := by
  rw [←a.angle]
  have hh : ∃ k : ℤ, 0<coord ⟨x,y,0⟩ v-k ∧ coord ⟨x,y,0⟩ v-k<2/7 := by
    simp only [halfHoles,List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl|rfl|rfl|rfl|rfl|rfl
    · use 0;norm_num [coord];constructor <;> linarith
    · use 0;norm_num [coord];constructor <;> linarith
    · use -1;norm_num [coord];constructor <;> linarith
    · use 1;norm_num [coord];constructor <;> linarith
    · use 1;norm_num [coord];constructor <;> linarith
    use -1;norm_num [coord];constructor <;> linarith
  obtain ⟨k,hk,ht⟩ := hh
  exact ⟨_,hk,ht,by rw [tick_sub,tick_iff.mpr ⟨k,rfl⟩,div_one]⟩

theorem half_seed (hc : M.c<0) (he : x+y=1/2) (hl : 5/56≤x) (hu : x≤3/28) :
    ∃ w : Germ M.L Mix.tip, M.q w M.atRoot M.a⁻¹ false=1 ∧ M.q w M.atRoot M.b true=1 ∧
      M.q w M.atRoot M.a⁻¹ true=1 ∧ M.q w M.atRoot M.b false=1 := by
  obtain ⟨w,ho,hq⟩ := M.lower_seed hc
  let D := M.mixedOrbit w M.atRoot a.mix ho
  have hh : ∀ v∈halfHoles,D.occ v≠1 := by
    intro v hv
    obtain ⟨t,ht,hu,hb⟩ := a.half_angle he hl hu v hv
    change M.occ w M.atRoot (M.bearing v)≠1
    rw [← hb]
    exact hq t (by simpa using ht) hu ht.ne'
  have hh' := forced_half D hh
  simp only [Play.Lamps.picked,halfWant,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,
    implies_true,and_true] at hh'
  refine ⟨w,?_⟩
  simpa [D,mixedOrbit,bearing] using hh'

theorem half_sign (he : x+y=1/2) : (M.b:ℂ) = -((M.a⁻¹:Circle) : ℂ) := by
  have h : (M.a:ℂ)*(M.b:ℂ) = -1 := by
    rw [← Circle.coe_mul,← a.ha,← a.hb,← tick_add,he,ray_tick,show (2:ℝ)*(1/2)=1 by norm_num,ray_one]
  rw [Circle.coe_inv]
  apply mul_left_cancel₀ (Circle.coe_ne_zero M.a)
  rw [mul_neg,mul_inv_cancel₀ (Circle.coe_ne_zero M.a),h]

theorem half_pull (hc : M.c<0) (he : x+y=1/2) (hl : 5/56≤x) (hu : x≤3/28) :
    let w := ((M.a⁻¹:Circle):ℂ)*(Mix.tip-M.c)
    w∈M.L.P ∧ -w∈M.L.P ∧ conj w∈M.L.P ∧ -conj w∈M.L.P ∧ 1/5< -M.c := by
  obtain ⟨w,h₁,h₂,h₃,h₄⟩ := a.half_seed hc he hl hu
  have ht := M.carries w M.atRoot M.a⁻¹ false (by omega)
  have hw := M.carries w M.atRoot M.b false (by omega)
  have hf := M.carries w M.atRoot M.a⁻¹ true (by omega)
  have hg := M.carries w M.atRoot M.b true (by omega)
  simp only [swapConj_true,swapConj_false,M.atRoot_apply,a.half_sign he,neg_mul,map_neg] at ht hw hf hg
  refine ⟨ht,hw,hf,hg,?_⟩
  have hn := M.central ht
  have hb : -(↑(-M.c):ℂ)+(tick (-x):ℂ)*(Mix.tip+ ↑(-M.c))∈Hepta.frame 7 1 := by
    rwa [ofReal_neg,neg_neg,← sub_eq_add_neg,tick_neg,a.ha]
  have hd := sine_shift a.xp (show x≤24/224 by linarith) (by norm_num)
    (back_sine a.xp (by linarith) hb)
  linarith only [hd,sn24.1,mul_le_mul_of_nonneg_left sd24.2 (neg_nonneg.mpr hc.le)]

end Hepta.Mirror.Hub.Normal

