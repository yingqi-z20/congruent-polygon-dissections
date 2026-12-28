module
public import Hepta.BowTrim

@[expose] public section
noncomputable section
namespace Hepta.Bow
open Complex
open scoped ComplexConjugate

open Real (pi)
open Q42 Gap Mix


theorem Within.coord {l h : ℤ} {t : ℝ} (ht : Within l h t) (x : ℤ) :
    Within l x t ∨ Within x h t := by
  rcases le_total (t*Dial.scale) x with hf|hf
  · exact .inl ⟨ht.1,hf⟩
  exact .inr ⟨hf,ht.2⟩

theorem Within.live {l h : ℤ} {t : ℝ} (ht : Within l h t) : ¬ h<l := by
  have he : l≤h := by exact_mod_cast ht.1.trans ht.2
  exact he.not_gt

theorem Box.Has.live {w : Box} {u : Angles} (hw : w.Has u) : w.dead=false := by
  simp [Box.dead,hw.1.live,hw.2.1.live,hw.2.2.live]

theorem Box.Has.split {w : Box} {u : Angles} (hw : w.Has u) (j : ℕ) :
    (w.left j).Has u ∨ (w.right j).Has u := by
  have ⟨hd,hr,hq⟩ := hw
  unfold left right Triple.set
  split
  · rcases hd.coord (w.mid j) with hh|hh
    · exact .inl ⟨hh,hr,hq⟩
    exact .inr ⟨hh,hr,hq⟩
  split
  · rcases hr.coord (w.mid j) with hh|hh
    · exact .inl ⟨hd,hh,hq⟩
    exact .inr ⟨hd,hh,hq⟩
  rcases hq.coord (w.mid j) with hh|hh
  · exact .inl ⟨hd,hr,hh⟩
  exact .inr ⟨hd,hr,hh⟩

end Hepta.Bow

