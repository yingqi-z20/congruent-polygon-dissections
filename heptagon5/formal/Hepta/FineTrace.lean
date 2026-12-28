module
public import Hepta.FineBand
public import Hepta.PetalWorld
public import Hepta.PetalTrail

@[expose] public section
noncomputable section
namespace Hepta.Fine
open Complex
open scoped ComplexConjugate

open Q42

open Petal Arc

structure Actual {L : Layout 7} (s : Setup) (F : Fan L s.n) (t : Param) (x : ℝ) : Prop where
  box : t.bounded
  c : F.c = t.c
  angle : F.η = ζ^s.arc
  map : ∀ z, F.g z = t.leg ρ true + (ζ^s.h * unit ρ x)*z

namespace Rope

def spin (s : Setup) (r : Rope) (k : ℕ) (b : Bool) :=
  roll ⟨b,0⟩ (roll ⟨false,s.arc*k⟩ r)

def step (s : Setup) (r : Rope) (e : Edge) : Rope :=
  let a := spin s r e.k e.mirror
  if e.fwd then move true false (roll ⟨false,s.h⟩ (tilt 1 (move false false a)))
  else move false true (tilt (-1) (roll (⟨false,1259*s.h⟩) (move true true a)))

def route (s : Setup) (i a : ℕ) : Petal.Path → Rope
  | .origin => move false true (seed i a)
  | .next p e => step s (route s i a p) e

def site (s : Setup) (i a : ℕ) (o : Observation) :=
  move false false (spin s (route s i a o.path) o.k false)

theorem site_valid (s : Setup) (i a : ℕ) (ha : a≤16) (o : Observation) :
    (site s i a o).valid := by
  change (route s i a o.path).valid
  generalize o.path=p
  induction p with
  | origin => exact ha
  | next p e ih => rw [route,step];split <;> exact ih

theorem back_act (k : ℕ) (z : ℂ) :
    Step.act ⟨false,1259*k⟩ ζ (Step.act ⟨false,k⟩ ζ z) = z := by
  simp only [Step.act,swapConj_false,backwards,← mul_assoc]
  rw [mul_comm (conj _),mul_conj',un]
  simp

variable {L : Layout 7} {s : Setup} {F : Fan L s.n} {t : Param} {x : ℝ}
    (f : Actual s F t x)
include f

theorem spin_ok (r : Rope) (k : ℕ) (b : Bool) (g : Iso) (z : ℂ)
    (he : r.val t x = g z-t.c) :
    (r.spin s k b).val t x = F.site g k b z-t.c := by
  simp only [spin,val,Step.act,pow_zero,one_mul,swapConj_false,Fan.site_apply,
    he,f.c,f.angle,pow_mul]
  cases b <;> simp only [swapConj_false,swapConj_true,map_add,conj_ofReal] <;> ring

theorem step_ok (r : Rope) (e : Edge) (g : Iso) (z : ℂ)
    (he : r.val t x = g z-t.c) :
    (r.step s e).val t x =
      (if e.fwd then F.g else F.g.symm) (F.site g e.k e.mirror z)-t.c := by
  rw [step]
  split
  · simp only [val,spin_ok f _ _ _ g z he,Step.act,swapConj_false,addend,
      Bool.false_eq_true,ite_false,ite_true,f.map,Param.leg,zpow_one]
    ring
  · rw [val,val,val,val,spin_ok f _ _ _ g z he]
    simp only [addend,Bool.false_eq_true,ite_false,ite_true,zpow_neg,zpow_one]
    generalize F.site g e.k e.mirror z=y
    obtain ⟨w,rfl⟩ := F.g.surjective y
    rw [IsometryEquiv.symm_apply_apply,f.map,Param.leg,ite_eq_left rfl]
    have h₁ : (t.c:ℂ)+t.p ρ+ζ^s.h*unit ρ x*w-t.c + -t.p ρ =
        Step.act ⟨false,s.h⟩ ζ (unit ρ x*w) := by
      rw [Step.act,swapConj_false]
      ring
    rw [h₁,back_act,inv_mul_cancel_left₀ (unit_ne main x),sub_eq_add_neg]

theorem route_ok (i a : ℕ) (p : Petal.Path) :
    (route s i a p).val t x = F.walk p (Plane.seed ρ i a)-t.c := by
  induction p with
  | origin => rfl
  | next p e ih => exact step_ok f _ e _ _ ih

theorem site_ok (i a : ℕ) (o : Observation) :
    (site s i a o).val t x = F.site (F.walk o.path) o.k false (Plane.seed ρ i a) := by
  rw [site,val,spin_ok f _ _ _ _ _ (route_ok f i a o.path)]
  simp [addend]

end Rope
end Hepta.Fine


