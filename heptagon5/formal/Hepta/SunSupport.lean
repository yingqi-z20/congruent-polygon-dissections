module
public import Hepta.SunDistinct

@[expose] public section
noncomputable section
namespace Hepta.Mix
open Complex
open scoped ComplexConjugate

open Real (pi)
open Q42 Gap


theorem cone_test {u z : ℂ} (hu : ‖u‖=1) (hz : 0<z.re)
    (hp : 1+u*z∈Hepta.frame 7 1) : u.re<(ρ^3).re := by
  by_contra! h₀
  have hc := Mix.h.halfbounds.1
  have hi : |u.im|≤|(ρ^3).im| := by
    apply le_of_sq_le_sq _ (abs_nonneg _)
    rw [sq_abs,sq_abs]
    have hl := sq_norm_sub_sq_re u
    have hr := sq_norm_sub_sq_re (ρ^3)
    rw [hu] at hl
    rw [Mix.h.un] at hr
    linarith only [hl,hr,pow_le_pow_left₀ hc.le h₀ 2]
  have ht := Mix.h.depth hp
  rw [norm_mul,hu,one_mul,mul_re] at ht
  have he : u.im*z.im≤|(ρ^3).im| * ‖z‖ := by
    apply (le_abs_self _).trans
    rw [abs_mul]
    exact mul_le_mul hi (abs_im_le_norm _) (abs_nonneg _) (abs_nonneg _)
  linarith only [ht,he,mul_pos (hc.trans_le h₀) hz]

theorem strict_disk {r : ℝ} {w : ℂ} (hw : ‖w‖≤r) (hn : w≠(r:ℂ)) : w.re<r := by
  apply lt_of_le_of_ne ((re_le_norm _).trans hw)
  intro he
  have ht := sq_norm_sub_sq_re w
  rw [he] at ht
  have hi : w.im=0 := by nlinarith only [ht,pow_le_pow_left₀ (norm_nonneg _) hw 2]
  exact hn (Complex.ext he hi)

end Hepta.Mix

namespace Hepta.Mirror.Hub.Sole
open Mix Gap Q42
open Complex

theorem support {M : Hub} {p : ℂ} (a : M.Sole p) (hp : p^7=1) (hh : 9<M.h)
    (hn : ¬M.E 64 0) {d : Circle} (hd : d^M.h=1) (hw : (d:ℂ)*((1-M.c:ℝ):ℂ)∈M.L.P) :
    ((M.u:ℂ)*d/p).re<(Mix.ρ^3).re := by
  let w := (M.L.f 0).symm p
  have hf : ‖w/(d:ℂ)‖≤1-M.c := by
    rw [norm_div,Circle.norm_coe,div_one]
    exact M.sharp_radius hn (a.held hp)
  have hd₀ := Circle.coe_ne_zero d
  have hp₀ := norm_ne_zero_iff.mp ((unit7 hp).trans_ne one_ne_zero)
  have he : (w/(d:ℂ)).re<1-M.c := strict_disk hf (by
    intro h
    exact a.distinct hp hh hn hd ((div_eq_iff hd₀).mp h |>.trans (mul_comm ..)))
  apply cone_test (z:=((1-M.c:ℝ):ℂ)-w/d)
    (by rw [norm_div,norm_mul,Circle.norm_coe,Circle.norm_coe,unit7 hp];norm_num)
    (by rw [sub_re,ofReal_re];linarith only [he])
  apply (spin_frame hp).mp
  have ht : M.t+(M.u:ℂ)*w=p := (M.single w).symm.trans ((M.L.f 0).apply_symm_apply p)
  convert M.along 0 hw using 1
  rw [M.single]
  field_simp
  linear_combination -ht

end Hepta.Mirror.Hub.Sole

