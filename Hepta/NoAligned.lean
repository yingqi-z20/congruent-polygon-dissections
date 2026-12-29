module
public import Hepta.All6
public import Hepta.OffAll
public import Hepta.HexOffset
public import Hepta.HighPeriod
public import Hepta.NoThree

@[expose] public section
noncomputable section
namespace Hepta
open Complex Jet
open scoped ComplexConjugate


namespace Mirror

theorem Hex.offset_real (M : Hex) : M.C ≠ M.A := M.offset Arc.proved6

theorem Frame.not_six_of_checks (F : Frame) (hc : Offset.Verified) : F.h ≠ 6 := by
  intro hh
  obtain ⟨M⟩ := F.hex hh
  exact (M.model M.offset_real).impossible hc
    (u:=-(M.F.u M.T.z:ℂ)) (by rw [norm_neg,Circle.norm_coe]) M.aim_slope

theorem Frame.high_of_checks (F : Frame) (hc : Offset.Verified) :
    ∃ M : Hub, M.h=F.h ∧ M.F.m=F.m := by
  rcases F.cases_all with h|h|h
  · exact (F.not_three h.1).elim
  · exact (F.not_six_of_checks hc h).elim
  exact F.high_model h.1

end Mirror

theorem Five.high_or_offset (h : Five 7) : Nonempty Mirror.Hub ∨
    ∃ (M : Mirror.Hex) (s : ℕ), M.C≠M.A ∧ s≤21 ∧ ∀ b : Offset.Certificate, b.check s=false := by
  obtain ⟨F⟩ := Mirror.frame h
  rcases F.cases_all with e|e|e
  · exact (F.not_three e.1).elim
  · right
    obtain ⟨M⟩ := F.hex e
    have hn : ¬ Offset.Verified := fun hc => F.not_six_of_checks hc e
    unfold Offset.Verified at hn
    push Not at hn
    obtain ⟨s,hs,hb⟩ := hn
    exact ⟨M,s,M.offset_real,hs,fun b => Bool.eq_false_iff.mpr (hb b)⟩
  obtain ⟨M,_⟩ := F.high_model e.1
  exact .inl ⟨M⟩

theorem Five.high_of_checks (h : Five 7) (hc : Offset.Verified) : Nonempty Mirror.Hub := by
  obtain ⟨F⟩ := Mirror.frame h
  obtain ⟨M,_⟩ := F.high_of_checks hc
  exact ⟨M⟩

end Hepta

