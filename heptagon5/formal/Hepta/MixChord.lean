module
public import Hepta.MixHalfPull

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


theorem conjugate_pair {p : ℂ} : M.pair p ↔ p∈M.L.part 0 ∨ conj p∈M.L.part 0 := by
  unfold pair
  apply or_congr_right
  constructor
  · rintro ⟨w,hw,rfl⟩
    exact ⟨w,hw,by rw [M.paired,conj_conj]⟩
  rintro ⟨w,hw,e⟩
  exact ⟨w,hw,by rw [M.paired,e,conj_conj]⟩

theorem cross_norm : ‖V 1-conj (V 2)‖=‖diagonal Mix.ρ‖ := by
  have he : (V 1-conj (V 2))*V 2=diagonal Mix.ρ := by
    rw [sub_mul,← inv_eq_conj (show ‖V 2‖=1 from unit_ray _),inv_mul_cancel₀ (norm_ne_zero_iff.mp
        (show ‖V 2‖≠0 from (unit_ray _).trans_ne one_ne_zero)),Mix.vertex,Mix.vertex,← pow_add]
    rfl
  rw [← he,norm_mul,show ‖V 2‖=1 from unit_ray _,mul_one]

theorem two_in_row (h₁ : M.pair (V 1)) (h₂ : M.pair (V 2)) :
    (V 1∈M.L.part 0 ∧ V 2∈M.L.part 0) ∨ (conj (V 1)∈M.L.part 0 ∧ conj (V 2)∈M.L.part 0) := by
  rcases M.conjugate_pair.mp h₁ with h₁|h₁ <;> rcases M.conjugate_pair.mp h₂ with h₂|h₂
  · exact .inl ⟨h₁,h₂⟩
  · exact False.elim ((M.no_diameter Mix.h 0 h₁ h₂).ne cross_norm)
  · have he := M.no_diameter Mix.h 0 h₁ h₂
    rw [← norm_conj (conj (V 1)-V 2),map_sub,conj_conj,cross_norm] at he
    exact False.elim (lt_irrefl _ he)
  exact .inr ⟨h₁,h₂⟩

structure Chord (m : ℕ) (δ : ℝ) : Prop where
  size : m=1 ∨ m=2
  orient : δ=m/7 ∨ δ= -(m/7)
  row : ∀ i : ℕ, i≤m → ray (δ+(2*i-m)/7)∈M.L.part 0
  absent : m=1 → ¬M.pair (V 2)

theorem chord2 (hc : M.c<0) (h₁ : M.pair (V 1)) (h₂ : M.pair (V 2)) :
    ∃ δ, M.Chord 2 δ := by
  have h₀ := M.together (M.outside_one hc) 0 (.inl rfl)
  have hz : ray 0=1 := by simp [ray,cis]
  rcases M.two_in_row h₁ h₂ with ⟨ha,hb⟩|⟨ha,hb⟩
  · refine ⟨2/7,.inr rfl,.inl (by norm_num),?_,by simp⟩
    rw [v1] at ha;rw [v2] at hb
    intro i hi
    interval_cases i <;> norm_num [hz] <;> assumption
  refine ⟨-(2/7),.inr rfl,.inr (by norm_num),?_,by simp⟩
  rw [v1,← ray_neg] at ha
  rw [v2,← ray_neg] at hb
  intro i hi
  interval_cases i <;> norm_num [hz] <;> norm_num at ha hb <;> assumption

theorem chord (hc : M.c<0) (h₁ : M.pair (V 1)) : ∃ m δ, M.Chord m δ := by
  by_cases h₂ : M.pair (V 2)
  · exact ⟨2,M.chord2 hc h₁ h₂⟩
  have h₀ := M.together (M.outside_one hc) 0 (.inl rfl)
  have hz : ray 0=1 := by simp [ray,cis]
  rcases M.conjugate_pair.mp h₁ with ha|ha
  · refine ⟨1,1/7,.inl rfl,.inl (by norm_num),?_,fun _ => h₂⟩
    rw [v1] at ha
    intro i hi
    interval_cases i <;> norm_num [hz] <;> assumption
  refine ⟨1,-(1/7),.inl rfl,.inr (by norm_num),?_,fun _ => h₂⟩
  rw [v1,← ray_neg] at ha
  intro i hi
  interval_cases i <;> norm_num [hz] <;> norm_num at ha <;> assumption

end Hepta.Mirror.Hub

