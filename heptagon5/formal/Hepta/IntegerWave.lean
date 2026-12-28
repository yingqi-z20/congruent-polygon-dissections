module
public import Hepta.SixthSine

@[expose] public section
noncomputable section
namespace Hepta.Mirror.Frame
open Complex Jet
open scoped ComplexConjugate

open Gr Finset Classical
variable (F : Frame) {j k : ℕ}

def step := F.u 0 / F.u 1
def tone := F.step ^ F.r

theorem step_period : F.step^F.h = 1 := by
  rw [step,div_pow,F.flat.mp dvd_rfl 1,div_self']

theorem sixth_root {x : Circle} (h : x^F.h = 1) : (x^F.r)^6=1 := by
  obtain ⟨k,hk⟩ := F.six F.basic
  rw [← pow_mul,hk,pow_mul,h,one_pow]

theorem tone_nz : Sixth.gap F.tone ≠ 0 := by
  rw [ne_eq,Sixth.gap_zero,tone,step,← pow_mul,div_pow,div_eq_one,← F.square_phase,← F.square_phase]
  exact fun e => (by decide : ¬3 ∣ 2) (triangle_three (F.triangle.mp F.basic) e)

def wave (t x : Circle) : ℤ :=
  if x^F.h=t^F.h then Sixth.sine F.tone ((x/t)^F.r) else 0

def batch (b : Bool) := univ.filter fun i => (F.P i).rev=b

/-- Vanishing of the signed rotation sum in both directions. -/
def Signal (f : Circle → ℤ) :=
  ∀ (b c l : Bool) (x : Circle), (∑ i ∈ F.batch b, f (x * swapInv l (F.u i))) =
    ∑ i ∈ F.batch c, f (x * swapInv l (F.u i))

theorem shared (l : Bool) (i : Fin 3) :
    (swapInv l (F.u i))^F.h = (swapInv l (F.u 0))^F.h := by
  cases l <;> simp only [swapInv_false,swapInv_true,inv_pow,F.flat.mp dvd_rfl i]

theorem wave_at (x t : Circle) (l : Bool) (i : Fin 3) :
    (F.wave t (x * swapInv l (F.u i)) : ℂ) * Sixth.gap F.tone =
    if (x * swapInv l (F.u 0))^F.h=t^F.h then
      Sixth.gap ((x/t)^F.r * (swapInv l (F.u i))^F.r) else 0 := by
  rw [wave,mul_pow x,mul_pow x,F.shared l i]
  split
  next he =>
    have h₁ : (x * swapInv l (F.u i) / t)^F.h=1 := by
      rw [div_pow,mul_pow,F.shared l i,he,div_self']
    rw [Sixth.proj (show F.tone^6=1 from F.sixth_root F.step_period) F.tone_nz (F.sixth_root h₁),
      mul_div_right_comm,mul_pow]
  simp

theorem tone_sum (b l : Bool) :
    ∑ i ∈ F.batch b, (((swapInv l (F.u i))^F.r:Circle):ℂ)
      = swapConj l (F.component F.r false) := by
  have e : F.component F.r b = F.component F.r false := by
    cases b
    · rfl
    exact (F.eq_parts.mp F.basic).symm
  rw [← e,component,← sum_filter]
  cases l <;> simp [batch,← inv_eq_conj (Circle.norm_coe _),map_sum]

theorem wave_sum (t x : Circle) (b l : Bool) :
    ((∑ i ∈ F.batch b, F.wave t (x * swapInv l (F.u i)) : ℤ):ℂ) * Sixth.gap F.tone =
    if (x * swapInv l (F.u 0))^F.h=t^F.h then
      let z := ((x/t:Circle):ℂ)^F.r * swapConj l (F.component F.r false)
      z - conj z else 0 := by
  rw [Int.cast_sum,sum_mul]
  simp_rw [F.wave_at]
  split
  · simp only [Sixth.gap,Circle.coe_mul,sum_sub_distrib,← map_sum,← mul_sum,F.tone_sum]
    rw [Circle.coe_pow]
  simp

theorem wave_signal (t : Circle) : F.Signal (F.wave t) := by
  intro b c l x
  apply Int.cast_injective (α:=ℂ)
  apply mul_right_cancel₀ F.tone_nz
  rw [F.wave_sum,F.wave_sum]

end Hepta.Mirror.Frame

