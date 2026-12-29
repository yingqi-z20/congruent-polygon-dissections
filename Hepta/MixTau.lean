module
public import Hepta.MixTrack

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

open Gap

open Mix Q42
open Filter hiding pi
open Real (pi)

variable {x y : ℝ}

theorem front_bound {u : ℂ} (hu : u≠0) {t : ℝ} (hl : -1/5<t) (hr : t<1/5)
    (hp : 1+ -(u*tick t)∈Hepta.frame 7 1) : |u.arg| < 9*pi/10 := by
  have he := Mix.h.depth hp
  rw [neg_re,neg_neg] at he
  have hn := mul_ne_zero hu (Circle.coe_ne_zero (tick t))
  have ha : |(u*tick t).arg|<pi/2 := abs_arg_lt_pi_div_two_iff.mpr
    (.inl ((mul_pos Mix.h.sine (norm_pos_iff.mpr (neg_ne_zero.mpr hn))).trans_le he))
  have hv : |(tick (-t):ℂ).arg|<2*pi/5 := by
    rw [tick_arg (by linarith) (by linarith),abs_lt]
    have h₁ := mul_lt_mul_of_pos_right hl Real.pi_pos
    have h₂ := mul_lt_mul_of_pos_right hr Real.pi_pos
    constructor <;> linarith
  have hw := (abs_add_le (u*tick t).arg (tick (-t):ℂ).arg).trans_lt (add_lt_add ha hv)
  have hq : (u*tick t).arg+(tick (-t):ℂ).arg∈Set.Ioc (-pi) pi := by
    obtain ⟨h₁,h₂⟩ := abs_lt.mp hw
    constructor <;> linarith [Real.pi_pos]
  rw [← arg_mul hn (Circle.coe_ne_zero _) hq,mul_assoc,← Circle.coe_mul,← tick_add,
      add_neg_cancel,tick_zero,Circle.coe_one,mul_one] at hw
  linarith

theorem no_tau (h : M.Steps x y) (hs : x+y<2/21) : M.t^7≠1 := by
  intro he
  have hn : M.t≠0 := by intro ht; simp [ht] at he
  obtain ⟨p,w,g,hg⟩ := M.surrounds
  have hu : ∀ᶠ z in (w.U : Filter ℂ), ∀ d : Cycle M.h, M.occ w g d.val=1 →
      ∃ t : ℝ, -1/5<t ∧ t<1/5 ∧ M.t+((↑(d.val*tick t):ℂ)*(M.u*g z))∈Hepta.frame 7 1 := by
    apply eventually_all.mpr
    intro d
    by_cases hb : M.occ w g d.val=1
    · obtain ⟨t,hl,hr,ha⟩ := M.near_top w g h hs _ hb
      exact (M.at_top w g _ ha).mono fun z hz _ => ⟨t,hl,hr,hz⟩
    exact Eventually.of_forall fun _ ht => (hb ht).elim
  obtain ⟨z,hz,hnz⟩ := (hu.and (fresh w g)).exists
  let v := -((M.u:ℂ)*g z)/M.t
  have hv : v≠0 := div_ne_zero (neg_ne_zero.mpr (mul_ne_zero (Circle.coe_ne_zero _) hnz)) hn
  obtain ⟨d,hd,ht,h₁⟩ := hg v hv
  obtain ⟨t,hl,hr,hp⟩ := hz ⟨d,hd⟩ ht
  have hm : 1+ -(v*d*tick t)∈Hepta.frame 7 1 := by
    apply (spin_frame he).mp
    change M.t+((↑(d*tick t):ℂ)*(M.u*g z))∈Hepta.frame 7 1 at hp
    convert hp using 1
    rw [Circle.coe_mul]
    unfold v
    field_simp
  have hh := front_bound (mul_ne_zero hv (Circle.coe_ne_zero d)) hl hr hm
  linarith [h.thin hs]

end Hepta.Mirror.Hub

