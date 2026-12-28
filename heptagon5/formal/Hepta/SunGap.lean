module
public import Hepta.SunRadius
public import Hepta.SunLines
public import Hepta.SunBands

@[expose] public section
noncomputable section
namespace Hepta.Mirror.Hub
open Complex Jet
open scoped ComplexConjugate

open Gr
variable {M : Hub} {j k : ℕ}

open Petal
open scoped Classical
variable {p : ℂ} (w : Germ M.L p) (g : Iso)

open Gap

open Mix Q42
open Filter hiding pi
open Real (pi)

variable {x y : ℝ}
open Mix.Play


namespace Normal

variable (a : M.Normal x y) (hc : 0<M.c)
include a hc

theorem narrow (h : M.E 64 0) : x<1/21 ∧ 4/5<y := by
  have he := M.e_upper hc
  have h₀ := a.xp
  have h₁ := a.xy
  have h₂ := a.bounded
  have h₃ : x<1/21 := by
    by_contra! hm
    by_cases h4 : x≤2/21
    · apply a.blocked upper1_closed (by simp [upper1]) _ he h
      simp [upper1,Satisfies,Row.ok,Row.eval]
      repeat' first | constructor | linarith
    by_cases h5 : x≤3/21
    · apply a.blocked upper2_closed (by simp [upper2]) _ he h
      simp [upper2,Satisfies,Row.ok,Row.eval]
      repeat' first | constructor | linarith
    by_cases h6 : x≤6/21
    · apply a.blocked upper3_closed (by simp [upper3]) _ he h
      simp [upper3,Satisfies,Row.ok,Row.eval]
      repeat' first | constructor | linarith
    by_cases h7 : x≤8/21
    · apply a.blocked upper4_closed (by simp [upper4]) _ he h
      simp [upper4,Satisfies,Row.ok,Row.eval]
      repeat' first | constructor | linarith
    apply a.blocked upper5_closed (by simp [upper5]) _ he h
    simp [upper5,Satisfies,Row.ok,Row.eval]
    repeat' first | constructor | linarith
  refine ⟨h₃,?_⟩
  by_contra! hm
  apply a.blocked upper0_closed (by simp [upper0]) _ he h
  simp [upper0,Satisfies,Row.ok,Row.eval]
  repeat' first | constructor | linarith

theorem branches (hx : x≤1/21) (hy : 4/5≤y) : x=5*y-4 ∨ y=5/6 := by
  have he := M.e_upper hc
  have h₁ : y≤5/6 := by
    by_contra! hm
    apply a.blocked upper6_closed (by simp [upper6]) _ he he
    simp [upper6,Satisfies,Row.ok,Row.eval]
    repeat' first | constructor | linarith
  have h₂ : x≤5*y-4 := by
    by_contra! hm
    apply a.blocked upper7_closed (by simp [upper7]) _ he he
    simp [upper7,Satisfies,Row.ok,Row.eval]
    repeat' first | constructor | linarith
  rcases h₁.eq_or_lt with h₁|h₁
  · exact .inr h₁
  rcases h₂.eq_or_lt with h₂|h₂
  · exact .inl h₂
  exfalso
  apply a.blocked upper8_closed (by simp [upper8]) _ he he
  simp [upper8,Satisfies,Row.ok,Row.eval]
  repeat' first | constructor | linarith

theorem sun_cases : ¬M.E 64 0 ∨ (x<1/21 ∧ 4/5<y ∧ (x=5*y-4 ∨ y=5/6)) := by
  by_cases h : M.E 64 0
  · obtain ⟨hx,hy⟩ := a.narrow hc h
    exact .inr ⟨hx,hy,a.branches hc hx.le hy.le⟩
  exact .inl h

end Normal
end Hepta.Mirror.Hub

