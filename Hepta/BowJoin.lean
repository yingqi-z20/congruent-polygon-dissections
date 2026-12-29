module
public import Hepta.BowPlan

@[expose] public section
namespace Hepta.Bow


theorem Sealed.fork {g : Job} {w : Box} (j : ℕ)
    (hl : Sealed g ((w.trim g).left j)) (hr : Sealed g ((w.trim g).right j)) : Sealed g w := by
  obtain ⟨l,hl⟩ := hl
  obtain ⟨r,hr⟩ := hr
  exact ⟨.fork j l r, by simp only [Plan.check,Bool.and_eq_true]; exact ⟨hl,hr⟩⟩

end Hepta.Bow

