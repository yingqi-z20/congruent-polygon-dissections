module

public import Rounding.Walk
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-! A simultaneous quadratic penalty for finitely many linear measurements.
The optimization domain is finite even when the ambient graph is infinite. -/

@[expose] public section

noncomputable section
namespace Rounding.Graph
open scoped Classical

variable {V E I : Type} (G : Graph V E)

def H (s : Finset E) (A : I → E → ℝ) (i : I) (z : E → ℝ) : ℝ :=
  ∑ e ∈ s, z e * A i e

def energy (s : Finset E) (A : I → E → ℝ) (T : Finset I) (z : E → ℝ) : ℝ :=
  ∑ i ∈ T, (H s A i z)^2

def Legal (s : Finset E) (f lo hi F : E → ℝ) : Prop :=
  IsIntOn s F ∧ G.Bal s (F-f) ∧
    (∀ e ∈ s, lo e ≤ F e ∧ F e ≤ hi e) ∧ ∀ e ∉ s, F e = f e

structure Minimizes (s : Finset E) (f lo hi : E → ℝ)
    (A : I → E → ℝ) (T : Finset I) (F : E → ℝ) : Prop where
  legal : G.Legal s f lo hi F
  minimal : ∀ y : E → ℝ, G.Legal s f lo hi y →
    energy s A T (F-f) ≤ energy s A T (y-f)

theorem legal_finite (s : Finset E) (f lo hi : E → ℝ) :
    {F | G.Legal s f lo hi F}.Finite := by
  let t (i : ↥s) : Set ℝ := (fun n : ℤ => (n : ℝ)) '' Set.Icc ⌊lo i⌋ ⌈hi i⌉
  have ht (i : ↥s) : (t i).Finite := (Set.finite_Icc _ _).image _
  let proj (F : E → ℝ) (i : ↥s) : ℝ := F i
  apply Set.Finite.of_finite_image (f := proj)
  · apply (Set.Finite.pi ht).subset
    rintro _ ⟨F, hF, rfl⟩
    change G.Legal s f lo hi F at hF
    rw [Set.mem_pi]
    intro i _
    obtain ⟨n, hn⟩ := hF.1 i i.property
    have ⟨hl, hu⟩ := hF.2.2.1 i i.property
    rw [hn] at hl hu
    exact ⟨n, ⟨Int.cast_le.mp ((Int.floor_le _).trans hl),
      Int.cast_le.mp (hu.trans (Int.le_ceil _))⟩, hn.symm⟩
  · intro F hF F' hF' he
    change G.Legal s f lo hi F at hF
    change G.Legal s f lo hi F' at hF'
    funext e
    by_cases h : e ∈ s
    · exact congrFun he ⟨e,h⟩
    · rw [hF.2.2.2 e h, hF'.2.2.2 e h]

theorem exists_minimizer (s : Finset E) (f lo hi : E → ℝ)
    (A : I → E → ℝ) (T : Finset I) (hex : ∃ F, G.Legal s f lo hi F) :
    ∃ F, G.Minimizes s f lo hi A T F := by
  let S := G.legal_finite s f lo hi
  have hx : S.toFinset.Nonempty := by
    obtain ⟨F, hF⟩ := hex
    exact ⟨F, S.mem_toFinset.mpr hF⟩
  obtain ⟨F,hF,he⟩ := Finset.exists_min_image S.toFinset
    (fun y => energy s A T (y-f)) hx
  exact ⟨F, S.mem_toFinset.mp hF, fun y hy => he y (S.mem_toFinset.mpr hy)⟩

theorem H_sub (s : Finset E) (A : I → E → ℝ) (i : I) (z y : E → ℝ) :
    H s A i (z-y) = H s A i z - H s A i y := by
  simp only [H, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

def cost (s : Finset E) (A : I → E → ℝ) (T : Finset I) (z : E → ℝ) (e : E) :=
  ∑ i ∈ T, H s A i z * A i e

theorem cost_sum (s : Finset E) (A : I → E → ℝ) (T : Finset I) (z y : E → ℝ) :
    ∑ i ∈ T, H s A i z * H s A i y = ∑ e ∈ s, y e * cost s A T z e := by
  unfold cost
  simp only [H, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  apply Finset.sum_congr rfl
  intro i _
  ring

end Rounding.Graph
