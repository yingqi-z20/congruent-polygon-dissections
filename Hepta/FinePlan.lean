module
public import Hepta.FineSheet

@[expose] public section
noncomputable section
namespace Hepta.Fine
open Complex
open scoped ComplexConjugate

open Q42

open Petal Arc

def Clear (s : Setup) (w : Zone) :=
  ∀ {L : Layout 7} {F : Fan L s.n} {t : Param} {x : ℝ},
    Actual s F t x → w.has t x → False

theorem certified {s : Setup} {w : Zone} (b : Book Sheet) (p : Tree)
    {a : Bits} (ht : Valid s.n a)
    (h : b.all (check a s.n)) (hp : p.check (b.map (region s)) w) : Clear s w := by
  intro L F t x f hw
  obtain ⟨i,z,hz,hg⟩ := Tree.pick hw hp
  rw [Book.get_map] at hg
  exact exclude f hz.1 ht hz.2 (Book.get_all h i) hg

theorem combine {s : Setup} {w : Zone} (d : AxisId)
    (hl : Clear s (w.cut d false)) (hr : Clear s (w.cut d true)) : Clear s w := by
  intro L F t x f hw
  exact (Zone.split hw d).elim (hl f) (hr f)

end Hepta.Fine


