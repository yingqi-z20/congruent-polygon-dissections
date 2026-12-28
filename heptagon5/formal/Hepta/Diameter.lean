module
public import Hepta.LongChord

@[expose] public section
noncomputable section
namespace Hepta.Q42
open Complex
open scoped ComplexConjugate

open Set
variable {ρ x y : ℂ}


variable (h : Compass ρ)
include h

theorem far_corners (hx : x∈crown 7 1) (hy : y∈crown 7 1)
    (hd : normSq (diagonal ρ) ≤ normSq (x-y)) :
    normSq (x-y)=normSq (diagonal ρ) ∧ (x-y)^14=(diagonal ρ)^14 := by
  have ha : x^7=1 := (show x^7=(1:ℂ)^7 from hx).trans (one_pow _)
  have hb : y^7=1 := (show y^7=(1:ℂ)^7 from hy).trans (one_pow _)
  have hn := crown_unit (by decide) (norm_one : ‖(1:ℂ)‖ = 1) hy
  have hy' : y≠0 := norm_ne_zero_iff.mp (hn.trans_ne one_ne_zero)
  obtain ⟨i,hi,he⟩ := h.seventh.eq_pow_of_pow_eq_one
    (show (x/y)^7=1 by rw [div_pow,ha,hb,div_one])
  rw [← pow_mul,eq_div_iff hy'] at he
  have hh : x-y = (ρ^(6*i)-1)*y := by rw [sub_mul,he,one_mul]
  have hs : normSq (x-y)=normSq (ρ^(6*i)-1) := by
    rw [hh,map_mul,←Complex.sq_norm y,hn,one_pow,mul_one]
  obtain ⟨hu,hv⟩ := far_dist h hi
  rw [hs] at hd ⊢
  refine ⟨le_antisymm hu hd,?_⟩
  rw [hh,mul_pow,hv hd,show y^14=1 by rw [show 14=7*2 by decide,pow_mul,hb,one_pow],mul_one]

theorem far_frame (hx : x∈frame 7 1) (hy : y∈frame 7 1)
    (hd : ‖diagonal ρ‖ ≤ ‖x-y‖) : (x-y)^14=(diagonal ρ)^14 := by
  obtain ⟨p,hp,q,hq,he⟩ := chord_support hx hy
  have hh := pow_le_pow_left₀ (norm_nonneg _) hd 2
  rw [Complex.sq_norm,Complex.sq_norm] at hh
  have hn := normSq_nonneg (p-q-(x-y))
  obtain ⟨hs,hv⟩ := far_corners h hp hq (by linarith)
  have ht : p-q=x-y := sub_eq_zero.mp (normSq_eq_zero.mp (by linarith))
  exact ht ▸ hv

theorem diagonal_ne : diagonal ρ ≠ 0 := by
  intro he
  have := h.prim.dvd_of_pow_eq_one 18 (sub_eq_zero.mp he)
  omega

end Hepta.Q42

