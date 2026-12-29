module
public import Hepta.SunFull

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


theorem far_norm : ‖V 1-conj (V 3)‖=‖diagonal Mix.ρ‖ := by
  have he : (V 1-conj (V 3))*V 3=conj (diagonal Mix.ρ) := by
    rw [sub_mul,← inv_eq_conj (show ‖V 3‖=1 from unit_ray _),inv_mul_cancel₀ (norm_ne_zero_iff.mp
        (show ‖V 3‖≠0 from (unit_ray _).trans_ne one_ne_zero)),Mix.vertex,Mix.vertex,← pow_add,
        diagonal,map_sub,map_one]
    rw [← Mix.h.reverse 24 18 rfl]
  rw [← norm_conj (diagonal _),← he,norm_mul,show ‖V 3‖=1 from unit_ray _,mul_one]

theorem across_pair {a b : ℂ} (h : ‖a-conj b‖=‖diagonal Mix.ρ‖) (ha : a∈M.L.part 0) :
    conj b∉M.L.part 0 := fun hb => (M.no_diameter Mix.h 0 ha hb).ne h

theorem opposite {a b : ℂ} (h : ‖a-conj b‖=‖diagonal Mix.ρ‖) (ha : conj a∈M.L.part 0) :
    b∉M.L.part 0 := fun hb => (M.no_diameter Mix.h 0 ha hb).ne (by
      rw [← norm_conj (conj a-b),map_sub,conj_conj,h])

theorem sun_three (hc : 0<M.c) (hn : ¬M.E 64 0) :
    (M.Sole (V 1) ∧ M.Sole (V 2) ∧ M.Sole (V 3)) ∨
    (M.Sole (conj (V 1)) ∧ M.Sole (conj (V 2)) ∧ M.Sole (conj (V 3))) := by
  have ⟨a₁,b₁,c₁⟩ := M.all_tips (k:=1) hc hn (by decide) (by decide)
  have ⟨a₂,b₂,c₂⟩ := M.all_tips (k:=2) hc hn (by decide) (by decide)
  have ⟨_,b₃,c₃⟩ := M.all_tips (k:=3) hc hn (by decide) (by decide)
  rcases M.two_in_row a₁ a₂ with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
  · exact .inl ⟨M.sole_at b₁ (fun h => opposite cross_norm h h₂),M.sole_at b₂
      (across_pair cross_norm h₁),M.sole_at b₃ (across_pair far_norm h₁)⟩
  exact .inr ⟨M.sole_at c₁ (by rw [conj_conj];exact fun h => across_pair cross_norm h h₂),
    M.sole_at c₂ (by rw [conj_conj];exact opposite cross_norm h₁),
    M.sole_at c₃ (by rw [conj_conj];exact opposite far_norm h₁)⟩

end Hepta.Mirror.Hub

