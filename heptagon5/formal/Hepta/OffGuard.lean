module
public import Hepta.OffTrace

@[expose] public section
noncomputable section
namespace Hepta.Offset
open Complex
open scoped ComplexConjugate

open Q42 Petal Arc
variable {ρ : ℂ}


namespace Cord
variable {L : Layout 7} {s : ℕ} {F : Model L} {t : Param4} {x : ℝ}
    (f : Actual s F ρ t x)
include f

theorem bump_ok (r : Cord) (k : ℕ) (b : Bool) :
    (r.bump k b).val ρ t x = r.val ρ t x + if b then -F.d k else F.d k := by
  have he : F.d k = ρ^(28*k)*(t.e:ℂ) := by
    rw [Model.d,map_pow,F.revω,f.angle,←pow_mul,←pow_mul,← Nat.mul_assoc,show 14*2=28 by decide,f.e]
  have hi : ρ^(28*k)*conj (ρ^(28*k)) = 1 := by rw [mul_conj',f.h.un];norm_num
  simp only [bump,val,Step.act,Step.back,pow_mod_eq f.h.prim.pow_eq_one,
    f.h.twist_act,Bool.not_false,swapConj_false,swapConj_true,amount,mul_add,← mul_assoc,hi,
    one_mul,he]
  cases b <;> simp

theorem guard_ok (i a : ℕ) (p : Offset.Path) (k j : ℕ) (minus : Bool) (r : ℕ)
    (hr : r<3) (hf : F.allowedAt (x:=Offset.seed ρ i a) p k) :
    ((route s i a p).guardPt k j minus r).val ρ t x ∈ frame 7 1 := by
  have hg := hf r hr
  cases minus
  · have he := hg.1 j
    simp only [guardPt,panel,spin,val,Step.act,pow_zero,one_mul,swapConj_false,amount,
      Bool.false_eq_true,ite_false,ite_true,bump_ok f,route_ok f,pow_mul]
    rw [add_comm _ (t.c:ℂ),← f.angle,← f.c,←sub_eq_add_neg]
    exact he
  · have he := hg.2 j
    simp only [guardPt,panel,spin,val,Step.act,pow_zero,one_mul,swapConj_false,amount,
      Bool.false_eq_true,ite_false,ite_true,bump_ok f,route_ok f,pow_mul,Axis.turn f.h,neg_one_mul]
    rw [add_comm _ (t.c:ℂ),← f.angle,← f.c,←sub_eq_add_neg]
    exact he

end Cord
end Hepta.Offset

