module

public import Poly.SectorAB
public import Poly.SectorCD
public import Poly.SectorE

@[expose] public section

/-! Reduction of arbitrary real shifts to the five possible families of
states. For interval D only the distinction between 3 and ≥5 is needed.
No integration or matrix-rank criterion is used. -/
noncomputable section
namespace Poly.Lift.Restrict

variable {d k : ℕ} {A : Fin k → Move} {T : Template} {F : Bool → ℝ → ℕ}
    {u v : Fin k} {lo hi : ℝ} {s o : Bool} {S : Table}

theorem Profile.full_cases (H : Profile S d F) (hf : Full S F true) :
    ∃ K L, Pattern S d K L := by
  have hc := H.small false 0
  by_cases h₀ : F false 0 = 0
  · exact ⟨.A,S.w,H.patternA hf h₀⟩
  by_cases h₁ : F false 0 = 1
  · exact ⟨.B,S.w,H.patternB hf h₁⟩
  have hd : Double F := by
    rintro (_|_)
    · omega
    · exact hf _ le_rfl H.pos
  exact H.patternCD hd hf

theorem Profile.five (H : Profile (table d A lo hi s o) d F) :
    ∃ s' K L, Pattern (table d A lo hi s' o) d K L := by
  by_cases ht : Full (table d A lo hi s o) F true
  · exact ⟨s,H.full_cases ht⟩
  by_cases hf : Full (table d A lo hi s o) F false
  · exact ⟨!s,H.reverse.full_cases hf⟩
  have hn : ShortBoth (table d A lo hi s o) F := by rintro (_|_); exact hf; exact ht
  have hd : Double F := by
    obtain ⟨b,hb⟩ := H.initial
    cases b
    · have hr : ShortBoth (table d A lo hi (!s) o) (fun b => F (!b)) := fun b => hn (!b)
      have h := H.reverse.both_start hr hb
      rintro (_|_)
      · exact hb
      · exact h
    · have h := H.both_start hn hb
      rintro (_|_)
      · exact h
      · exact hb
  obtain ⟨L,M,hL,hM,he,hne⟩ := H.widths hd hn
  rcases lt_or_gt_of_ne hne with e|e
  · have hh : M = (table d A lo hi s o).w-L := by linarith
    rw [hh] at hM
    exact ⟨s,.E,L,H.patternE hd ⟨hL,hM,by linarith⟩⟩
  · have hh : L = (table d A lo hi s o).w-M := by linarith
    rw [hh] at hL
    refine ⟨!s,.E,M,H.reverse.patternE (fun b => hd (!b)) ⟨?_,?_,?_⟩⟩
    · exact ⟨hM.pos,hM.le,hM.full,hM.drop⟩
    · exact ⟨hL.pos,hL.le,hL.full,hL.drop⟩
    · change 2*M < (table d A lo hi s o).w
      linarith

theorem five_cases (hd : 2 ≤ d) (hl : Legal T A) (ht : Tiles d T A)
    (hu : Extremes A u v) (h₀ : 2*d < k) (h₁ : k < 2*(2*d)) (h₂ : 2*k ≠ 3*(2*d))
    (o : Bool) :
    ∃ s K L, Pattern (table d A (A u).shift (A v).shift s o) d K L := by
  obtain ⟨F,hF⟩ := profile_exists hd hl ht hu h₀ h₁ h₂ false o
  exact hF.five

end Poly.Lift.Restrict
