module
public import Hepta.MixChord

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


def Full (p : ℂ) := ∀ w : Germ M.L p,
  M.q w M.atRoot M.a⁻¹ false=1 ∧ M.q w M.atRoot M.b true=1

theorem two_columns (hr : M.rev=true) (ho : M.occ w g 1=1)
    (ha : M.occ w g M.a≠1) (hb : M.occ w g M.b⁻¹≠1) :
    M.q w g M.a⁻¹ false=1 ∧ M.q w g M.b true=1 := by
  have h₀ := M.occ_bound w g M.a
  have h₁ := M.occ_bound w g M.b⁻¹
  have h₂ := M.balance w g 1
  have h₃ := M.balance w g M.b⁻¹
  rw [ho,one_mul,one_mul,hr,Bool.not_true] at h₂
  rw [inv_mul_cancel] at h₃
  rw [occ,one_div,one_div,hr] at ho
  have h₄ := M.balance w g M.b⁻¹
  rw [hr,Bool.not_true] at h₄
  simp only [occ,hr,div_self'] at ha hb h₀ h₁ h₃ h₄
  omega

variable {M}
namespace Steps
variable (a : M.Steps x y)
include a

theorem b_inv : tick y=M.b⁻¹ := by rw [← a.hb,tick_neg,inv_inv]

theorem both {p : ℂ} (w : Germ M.L p) (ho : M.occ w M.atRoot 1=1)
    (ha : M.occ w M.atRoot (tick x)≠1) (hb : M.occ w M.atRoot (tick y)≠1) :
    M.q w M.atRoot M.a⁻¹ false=1 ∧ M.q w M.atRoot M.b true=1 :=
  M.two_columns w M.atRoot a.flip ho (a.ha ▸ ha) (a.b_inv ▸ hb)

theorem back (hc : M.c<0) (hs : x+y<2/7) :
    Real.sin ((1/7-min x y)*pi)≤-M.c*Real.sin ((2/7-min x y)*pi) := by
  obtain ⟨w,ho,hq⟩ := M.lower_seed hc
  have hx := a.xp
  have hy := a.yp
  obtain ⟨h₁,h₂⟩ := a.both w ho (hq x (by linarith) (by linarith) hx.ne')
    (hq y (by linarith) (by linarith) hy.ne')
  have hn : -(↑(-M.c):ℂ)+(tick (-(min x y)):ℂ)*(Mix.tip+ ↑(-M.c))∈Hepta.frame 7 1 := by
    rw [ofReal_neg,neg_neg,← sub_eq_add_neg]
    rcases le_total x y with h|h
    · rw [min_eq_left h,tick_neg,a.ha]
      have he := M.central (M.carries w M.atRoot M.a⁻¹ false (by omega))
      rwa [M.atRoot_apply,swapConj_false] at he
    rw [min_eq_right h,a.hb]
    have he : 0<M.occ w M.atRoot M.b := by rw [occ,a.flip,h₂];omega
    simpa only [M.atRoot_apply] using M.hit w M.atRoot M.b he
  exact back_sine (lt_min hx hy) ((min_le_left _ _).trans_lt (by linarith)) hn

theorem pull {p : ℂ} {v f : ℝ} (hp : p=ray v) (hv : 0<v) (hs : v<1) (hc : M.c<0)
    (hn : ¬M.pair p) (hx : x<f) (hy : y<f) (hf : f<1)
    (he : M.c*Real.sin (f*pi)≤Real.sin ((v+f)*pi)) : M.Full p := by
  intro w
  have hh (t : ℝ) (ht : 0<t) (hu : t<f) : M.occ w M.atRoot (tick t)≠1 := by
    intro ho
    have hq := M.hit w M.atRoot (tick t) (by omega)
    rw [M.atRoot_apply,hp] at hq
    exact he.not_gt (reaches hc hv hs ht hu hf hq)
  exact a.both w (M.seed_occ w hn) (hh _ a.xp hx) (hh _ a.yp hy)

theorem full_tip (hc : M.c<0) (hs : x+y<2/7) : M.Full Mix.tip := by
  have h₁ := a.xp
  have h₂ := a.yp
  have h₃ := min_le_left x y
  have h₄ := min_le_right x y
  apply a.pull (f:=2/7-min x y) tip_ray (by norm_num) (by norm_num) hc
    (M.negative Mix.h hc).2.1 (by linarith) (by linarith) (by linarith [lt_min h₁ h₂])
  rw [show (6/7+(2/7-min x y))*pi=(1/7-min x y)*pi+pi by ring,Real.sin_add_pi]
  linarith only [a.back hc hs]

theorem full_two (hc : M.c<0) (hs : x+y<2/7) (hn : ¬M.pair (V 2)) : M.Full (V 2) := by
  have h₁ := a.xp
  have h₂ := a.yp
  apply a.pull (f:=3/7) v2 (by norm_num) (by norm_num) hc hn
    (by linarith) (by linarith) (by norm_num)
  rw [show (4/7+3/7:ℝ)=1 by norm_num,one_mul,Real.sin_pi]
  exact mul_nonpos_of_nonpos_of_nonneg hc.le (sin_turn (by norm_num) (by norm_num)).le

end Steps
end Hepta.Mirror.Hub

