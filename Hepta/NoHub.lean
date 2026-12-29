module
public import Hepta.TipClose
public import Hepta.BowFinish
public import Hepta.NoAligned

@[expose] public section
noncomputable section
namespace Hepta
open Mirror

/-- None of the high relative orders is possible. -/
theorem Mirror.Hub.impossible (M : Hub) : False := by
  obtain ⟨N,x,y,_,_,a,h⟩ := M.reduced
  rcases h with ⟨he,hx,hu,_,s,hs,hl,ht⟩|⟨hx,hy,he⟩
  · exact a.no_half N.positive_center he hx hu hs hl ht
  exact a.no_narrow N.positive_center hx hy he

theorem Mirror.Frame.only_six (F : Frame) : F.h=6 := by
  rcases F.cases_all with e|e|e
  · exact (F.not_three e.1).elim
  · exact e
  obtain ⟨M,_⟩ := F.high_model e.1
  exact M.impossible.elim

theorem Five.only_hex (h : Five 7) : Nonempty Hex := by
  obtain ⟨F⟩ := Mirror.frame h
  exact F.hex F.only_six

/-- The certificate hypothesis is a proposition, not an axiom. -/
theorem not_five_of_verified (hv : Offset.Verified) : ¬ Five 7 := by
  intro h
  obtain ⟨M⟩ := h.high_of_checks hv
  exact M.impossible

end Hepta
