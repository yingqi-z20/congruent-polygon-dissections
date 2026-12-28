module
public import Hepta.BowReceive

@[expose] public section
noncomputable section
namespace Hepta.Mirror.Hub.Bar
open Complex Jet
open scoped ComplexConjugate

open Gr
variable {M : Hub} (B : M.Bar) {j k : ℕ}

open Petal
open scoped Classical
open Bow

open Gap

open Mix Q42
open Filter hiding pi
open Real (pi)

variable {x y : ℝ}


theorem carry (e : Bool) {i : ℕ} (hi : demands (B.choice e) i) :
    swapConj (Bow.rev i) (ray ((Bow.arc i-B.job.rot).eval B.angles)*(ray (B.job.edge e/14)-M.t))
      ∈M.L.P := by
  obtain ⟨_,w,_,ha,he⟩ := B.ending e
  rw [Form.eval_sub,ray_sub,B.rot,B.mark,← ha,M.single,add_sub_cancel_left,← mul_assoc,
    div_mul_cancel₀ _ (Circle.coe_ne_zero _)]
  exact he i hi

theorem moved (e : Bool) {i : ℕ} (hi : demands (B.choice e) i) (hn : Bow.rev i=false) :
    M.t+ray ((Bow.arc i).eval B.angles)*(ray (B.job.edge e/14)-M.t) ∈ Hepta.frame 7 1 := by
  have he := M.along 0 (B.carry e hi)
  rw [hn,swapConj_false,M.single,Form.eval_sub,ray_sub,B.rot,← mul_assoc,
      mul_div_cancel₀ _ (Circle.coe_ne_zero _)] at he
  exact he

theorem outside (e : Bool) {i : ℕ} (hi : demands (B.choice e) i) (j : ℕ) :
    (B.job.intoX e i j).holds B.angles B.pt := by
  obtain ⟨_,w,hw,ha,he⟩ := B.ending e
  have hd := displacement hw ha
  unfold Job.intoX
  split
  next hr =>
    rw [f_assoc,f_sub]
    refine ⟨?_,?_⟩
    · change ‖ray (↑(-B.job.edge e:ℤ)/14)-conj M.t‖≤2
      rw [Int.cast_neg,neg_div,ray_neg,← map_sub,norm_conj]
      exact hd
    apply B.external
    change M.t+ray _*(ray (↑(-B.job.edge e:ℤ)/14)-conj M.t)∈Hepta.frame 7 1
    rw [Int.cast_neg,neg_div,ray_neg,← map_sub,Form.eval_sub,Form.eval_add,ray_sub,ray_add,B.rot,
        B.mark,← pow_two]
    have ht := M.along 0 (he i hi)
    change M.L.f 0 (swapConj (Bow.rev i) _) ∈ Hepta.frame 7 1 at ht
    rw [hr,swapConj_true,← M.reversed_eq,ha,reversed,reflectU,Circle.coe_div,Circle.coe_pow] at ht
    exact ht
  refine ⟨hd,?_⟩
  apply B.external
  exact B.moved e hi (by simpa using (show ¬Bow.rev i=true by assumption))

theorem inside (e : Bool) {i : ℕ} (hi : demands (B.choice e) i) (k j : ℕ) :
    (B.job.intoY e i k j).holds B.angles B.pt := by
  obtain ⟨_,w,hw,ha,-⟩ := B.ending e
  rw [Job.intoY,f_sub,f_assoc]
  apply B.internal _ _ _ (displacement hw ha)
  have hh := B.turn k (B.carry e hi)
  rw [Form.eval_add,ray_add,mul_comm (ray _),mul_assoc]
  cases hr : Bow.rev i
  · rw [hr,swapConj_false] at hh
    exact hh
  rw [hr,swapConj_true] at hh
  rw [ite_eq_left rfl,Form.eval_neg,ray_neg]
  simpa only [map_add,map_mul,conj_ofReal,starRingEnd_self_apply] using in_flip hh

end Hepta.Mirror.Hub.Bar

