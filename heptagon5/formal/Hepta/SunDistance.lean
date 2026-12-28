module
public import Hepta.SunDirect
public import Hepta.SunSound

@[expose] public section
noncomputable section
namespace Hepta.Mix
open Complex
open scoped ComplexConjugate

open Real (pi)
open Q42 Gap


theorem outside_one {t : ℝ} (h : (tick t:ℂ).re<(ρ^3).re) : 1/14< |t| := by
  by_contra! he
  rw [apothem,ray_tick,ray_real] at h
  apply h.not_ge
  apply cosine_radius _ (by norm_num)
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  linarith

theorem outside_two {t : ℝ} (h : (tick t:ℂ).re≤(ρ^6).re)
    (hn : (tick t:ℂ)^7≠1) : 1/7< |t| := by
  have ht : 1/7≤|t| := le_of_not_gt fun he =>
    h.not_gt (near_one (abs_lt.mp he).1 (abs_lt.mp he).2)
  refine lt_of_le_of_ne ht ?_
  intro he
  apply hn
  have hf : (tick t)^7=1 := by
    rw [← tick_nat]
    rcases le_total 0 t with hh|hh
    · rw [abs_of_nonneg hh] at he
      exact tick_iff.mpr ⟨1,by push_cast;linarith⟩
    rw [abs_of_nonpos hh] at he
    exact tick_iff.mpr ⟨-1,by push_cast;linarith⟩
  rw [← Circle.coe_pow,hf,Circle.coe_one]

def peg (t : ℝ) := t= -(1/7) ∨ t=0 ∨ t=1/7

theorem enclose {s t r : ℝ} (hr : 1/14≤r)
    (hm : ∀ e, peg e → ∀ n : ℤ, r< |s-(t+1/2+e)-n|) :
    ∃ n : ℤ, |14*(s-t-n)|<5-14*r := by
  obtain ⟨k,hk,hk'⟩ : ∃ k : ℤ, k≤s-(t+1/2) ∧ s-(t+1/2)<k+1 :=
    ⟨_,Int.floor_le _,Int.lt_floor_add_one _⟩
  have h₁ := hm 0 (.inr (.inl rfl)) k
  have h₂ := hm 0 (.inr (.inl rfl)) (k+1)
  have h₃ := hm (1/7) (.inr (.inr rfl)) k
  have h₄ := hm (-(1/7)) (.inl rfl) (k+1)
  push_cast at h₂ h₄
  refine ⟨k+1,?_⟩
  push_cast
  rw [abs_of_nonneg (by linarith : 0≤s-(t+1/2+0)-k)] at h₁
  rw [abs_of_nonpos (by linarith : s-(t+1/2+0)-(k+1)≤0)] at h₂
  rw [lt_abs] at h₃ h₄
  apply abs_lt.mpr
  rcases h₃ with h₃|h₃ <;> rcases h₄ with h₄|h₄ <;> constructor <;> linarith

end Hepta.Mix

