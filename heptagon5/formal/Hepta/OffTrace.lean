module
public import Hepta.OffPair

@[expose] public section
noncomputable section
namespace Hepta.Offset
open Complex
open scoped ComplexConjugate

open Q42 Petal Arc
variable {ρ : ℂ}


structure Actual {L : Layout 7} (s : ℕ) (F : Model L) (ρ : ℂ) (t : Param4) (x : ℝ) : Prop where
  h : Compass ρ
  box : t.legal
  c : F.c = t.c
  e : F.e = t.e
  angle : F.ω = ρ^14
  map : ∀ z, F.g z = t.c + t.toParam.p ρ + (ρ^s * unit ρ x)*z

namespace Cord

def spin (r : Cord) (k : ℕ) (b : Bool) :=
  roll ⟨b,0⟩ (roll ⟨false,14*k⟩ r)

def step (s : ℕ) (r : Cord) (e : Edge) : Cord :=
  match e.kind with
  | .q => move .c true (tilt (-1) (roll (Step.back ⟨false,s⟩)
      (move .p true (spin r e.k e.mirror))))
  | .x => move .p false (roll ⟨false,s⟩ (tilt 1 (move .c false (spin r e.k e.mirror))))
  | .j => move .e false (roll ⟨false,21⟩ (spin r e.k false))

def route (s i a : ℕ) : Offset.Path → Cord
  | [] => move .c true (seed i a)
  | e::p => step s (route s i a p) e

def panel (r : Cord) (k : ℕ) := move .c false (spin r k false)

def bump (r : Cord) (k : ℕ) (b : Bool) :=
  roll ⟨false,28*k⟩ (move .e b (roll (Step.back ⟨false,28*k⟩) r))

def guardPt (r : Cord) (k j : ℕ) (minus : Bool) (i : ℕ) :=
  let u := bump r k false
  let v := if minus then roll ⟨false,21⟩ u else u
  panel (bump v i true) j

theorem route_valid (s i a : ℕ) (ha : good a) (p : Offset.Path) :
    (route s i a p).valid := by
  induction p with
  | nil => exact ha
  | cons e p ih => rw [route,step];split <;> exact ih

theorem guard_valid {r : Cord} (hr : r.valid) (k j : ℕ) (minus : Bool) (i : ℕ) :
    (guardPt r k j minus i).valid := by cases minus <;> exact hr

variable {L : Layout 7} {s : ℕ} {F : Model L} {t : Param4} {x : ℝ}
    (f : Actual s F ρ t x)
include f

theorem spin_ok (r : Cord) (k : ℕ) (b : Bool) (g : Iso) (z : ℂ)
    (he : r.val ρ t x = g z-t.c) :
    (r.spin k b).val ρ t x = F.site g k b z-t.c := by
  simp only [spin,val,Step.act,pow_zero,one_mul,swapConj_false,Model.site_apply,
    he,f.c,f.angle,pow_mul]
  cases b <;> simp only [swapConj_false,swapConj_true,map_add,conj_ofReal] <;> ring

theorem step_ok (r : Cord) (e : Edge) (g : Iso) (z : ℂ)
    (he : r.val ρ t x = g z-t.c) :
    (r.step s e).val ρ t x = F.next g e z-t.c := by
  rcases e with ⟨_|_|_,k,b⟩
  · simp only [step,val,spin_ok f _ _ _ g z he,amount,ite_true,
      zpow_neg,zpow_one,Model.next,IsometryEquiv.trans_apply]
    generalize F.site g k b z=y
    obtain ⟨w,rfl⟩ := F.g.surjective y
    rw [IsometryEquiv.symm_apply_apply,f.map]
    have h₁ : (t.c:ℂ)+t.toParam.p ρ+ρ^s*unit ρ x*w-t.c + -t.toParam.p ρ =
        Step.act ⟨false,s⟩ ρ (unit ρ x*w) := by
      rw [Step.act,swapConj_false]
      ring
    rw [h₁,Step.back_act f.h,inv_mul_cancel_left₀ (unit_ne f.h x),sub_eq_add_neg]
  · simp only [step,val,spin_ok f _ _ _ g z he,Step.act,swapConj_false,amount,
      Bool.false_eq_true,ite_false,zpow_one,Model.next,IsometryEquiv.trans_apply,f.map]
    ring
  · simp only [step,val,spin_ok f _ _ _ g z he,Step.act,swapConj_false,amount,
      Bool.false_eq_true,ite_false,Model.next,IsometryEquiv.trans_apply,F.back_apply,
      Axis.turn f.h,f.c,f.e]
    ring

theorem route_ok (i a : ℕ) (p : Offset.Path) :
    (route s i a p).val ρ t x = F.walk p (Offset.seed ρ i a)-t.c := by
  induction p with
  | nil => rfl
  | cons e p ih => exact step_ok f _ e _ _ ih

theorem panel_ok (i a : ℕ) (p : Offset.Path) (k : ℕ) :
    ((route s i a p).panel k).val ρ t x =
      F.site (F.walk p) k false (Offset.seed ρ i a) := by
  rw [panel,val,spin_ok f _ _ _ _ _ (route_ok f i a p)]
  simp [amount]

end Cord
end Hepta.Offset

