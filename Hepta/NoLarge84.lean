module
public import Hepta.Rank84

@[expose] public section
noncomputable section
namespace Hepta.Mirror.Frame
open Complex Jet
open scoped ComplexConjugate

open Gr Finset
variable (F : Frame) {j k : ℕ}

theorem large_not84 (hh : 6<F.h) : F.m≠84 := by
  intro hm
  obtain ⟨G,z,r,hr,⟨h⟩⟩ := Q84.fit84 F hm hh
  exact (Q84.solved_all r hr).excludes hr h

/-- At every relative order above six, the same output center on the
reflection axis works for the three aligned maps. -/
theorem center_all (hh : 6<F.h) :
    ∃ C A, F.Common C A ∧ C=conj C ∧ (F.unified → A≠conj A) ∧ (¬F.unified → A+C≠0) := by
  obtain ⟨C,A,hc,he,hd,hm⟩ := F.on_mirror hh (F.large_not84 hh)
  exact ⟨C,A,hc,he,hd,by rwa [← he] at hm⟩

theorem cases_all :
    (F.h=3 ∧ F.unified) ∨ F.h=6 ∨
    (6<F.h ∧ ∃ C A, F.Common C A ∧ C=conj C ∧
      (F.unified → A≠conj A) ∧ (¬F.unified → A+C≠0)) := by
  by_cases h : 6<F.h
  · exact .inr (.inr ⟨h,F.center_all h⟩)
  have := F.three_h
  have := F.hpos
  by_cases he : F.h=6
  · exact .inr (.inl he)
  have hu : F.h=3 := by omega
  left
  refine ⟨hu,(F.thirds F.basic).mp ?_⟩
  rw [hu]
  exact dvd_mul_left ..

end Hepta.Mirror.Frame

