module
public import Hepta.PetalProbe

@[expose] public section
noncomputable section
namespace Hepta.Petal
open Complex
open scoped ComplexConjugate


open Q42

structure Setup where
  n : ℕ
  arc : ℕ
  h : ℕ

structure Instance {L : Layout 7} (s : Setup) (F : Fan L s.n) (ρ : ℂ) (t : Param) : Prop where
  h : Compass ρ
  box : t.bounded
  c : F.c = t.c
  unit : F.η = ρ^s.arc
  map : ∀ x, F.g x = t.leg ρ true + ρ^s.h*x

inductive Trail where
  | base (j a : ℕ)
  | roll (r : Step) (p : Trail)
  | move (full rev : Bool) (p : Trail)

namespace Trail

def valid : Trail → Prop
  | .base _ a => a ≤ 16
  | .roll _ p => p.valid
  | .move _ _ p => p.valid

def val (ρ : ℂ) (t : Param) : Trail → ℂ
  | .base j a => Plane.seed ρ j a
  | .roll f p => f.act ρ (val ρ t p)
  | .move q b p => val ρ t p + if b then -t.leg ρ q else t.leg ρ q

def read : Trail → ℕ → Plane
  | .base j a,n => Plane.anchor j a n
  | .roll f p,n => read p (f.phase n)
  | .move q b p,n => (read p n).add
      (if b then (Plane.delta q n).flip else Plane.delta q n)

theorem read_ok {ρ : ℂ} {t : Param} (h : Compass ρ) (ht : t.bounded)
    (p : Trail) (hp : p.valid) (n : ℕ) :
    (p.read n).tracks t ((ρ^n*p.val ρ t).re*H*16) := by
  induction p generalizing n with
  | base j a => exact Plane.anchor_ok h t j a n hp
  | roll f p ih => rw [read,val,Step.phase_act h]; exact ih hp _
  | move q b p ih =>
    have ha := Plane.delta_ok h ht q n
    rw [read,val,mul_add,add_re,add_mul,add_mul]
    cases b
    · exact (ih hp _).add ha
    · simp only [ite_true,mul_neg,neg_re,neg_mul]
      exact (ih hp _).add ha.flip

def site (s : Setup) (p : Trail) (k : ℕ) (b : Bool) :=
  roll ⟨b,0⟩ (move false false (roll ⟨false,s.arc*k⟩ (move false true p)))

def step (s : Setup) (p : Trail) (e : Edge) : Trail :=
  let a := site s p e.k e.mirror
  if e.fwd then move true false (roll ⟨false,s.h⟩ a)
  else roll (Step.back ⟨false,s.h⟩) (move true true a)

def route (s : Setup) (j a : ℕ) : Petal.Path → Trail
  | .origin => base j a
  | .next p e => step s (route s j a p) e

theorem route_ok (s : Setup) (j a : ℕ) (ha : a ≤ 16) (p : Petal.Path) :
    (route s j a p).valid := by
  induction p with
  | origin => exact ha
  | next p e ih => rw [route,step]; split <;> exact ih

variable {L : Layout 7} {s : Setup} {F : Fan L s.n} {ρ : ℂ} {t : Param}
    (f : Instance s F ρ t)
include f

theorem site_ok (p : Trail) (k : ℕ) (b : Bool) (g : Iso) (x : ℂ) (he : p.val ρ t = g x) :
    (p.site s k b).val ρ t = F.site g k b x := by
  simp only [site,val,Step.act,pow_zero,one_mul,swapConj_false,Param.leg,
    Bool.false_eq_true,ite_true,ite_false,Fan.site_apply,he,f.c,f.unit,pow_mul]
  congr 1
  ring

theorem step_ok (p : Trail) (e : Edge) (g : Iso) (x : ℂ) (he : p.val ρ t = g x) :
    (p.step s e).val ρ t =
       (if e.fwd then F.g else F.g.symm) (F.site g e.k e.mirror x) := by
  rw [step]
  split
  · rw [val,val,site_ok f _ _ _ g x he,Step.act,swapConj_false,ite_eq_right (by decide : ¬false=true),f.map,add_comm]
  · rw [val,val,site_ok f _ _ _ g x he,ite_eq_left rfl]
    generalize F.site g e.k e.mirror x = y
    obtain ⟨w,rfl⟩ := F.g.surjective y
    rw [IsometryEquiv.symm_apply_apply,f.map,add_right_comm,add_neg_cancel,zero_add]
    exact Step.back_act f.h ⟨false,s.h⟩ _

theorem route_val (j a : ℕ) (p : Petal.Path) :
    (route s j a p).val ρ t = F.walk p (Plane.seed ρ j a) := by
  induction p with
  | origin => rfl
  | next p e ih => exact step_ok f _ e _ _ ih

end Trail
end Hepta.Petal
