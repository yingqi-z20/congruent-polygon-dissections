module
public import Hepta.ArcScript

@[expose] public section
noncomputable section
namespace Hepta.Arc
open Complex
open scoped ComplexConjugate

open Q42 Petal
variable {ρ : ℂ}


structure Zone where
  space : Box
  seg : Segment

inductive AxisId where
  | c | x | y | angle

def beginZone : Zone := ⟨initial,Segment.first⟩

namespace Zone
def has (w : Zone) (t : Param) (x : ℝ) := w.space.has t ∧ w.seg.contains x

def cut (w : Zone) (d : AxisId) (b : Bool) : Zone :=
  match d with
  | .c => ⟨w.space.cut .c b,w.seg⟩
  | .x => ⟨w.space.cut .x b,w.seg⟩
  | .y => ⟨w.space.cut .y b,w.seg⟩
  | .angle => ⟨w.space,if b then w.seg.right else w.seg.left⟩

theorem split {w : Zone} {t : Param} {x : ℝ} (h : w.has t x) (d : AxisId) :
    (w.cut d false).has t x ∨ (w.cut d true).has t x := by
  rcases h with ⟨hs,hu⟩
  cases d
  · exact (Box.cover hs .c).imp (fun ht => ⟨ht,hu⟩) (fun ht => ⟨ht,hu⟩)
  · exact (Box.cover hs .x).imp (fun ht => ⟨ht,hu⟩) (fun ht => ⟨ht,hu⟩)
  · exact (Box.cover hs .y).imp (fun ht => ⟨ht,hu⟩) (fun ht => ⟨ht,hu⟩)
  · exact (Segment.cover hu).imp (fun ht => ⟨hs,ht⟩) (fun ht => ⟨hs,ht⟩)

end Zone

inductive Tree where
  | leaf (i : ℕ)
  | fork (d : AxisId) (l r : Tree)

def Tree.check (b : Book Region) : Tree → Zone → Bool
  | .leaf i,w => (b.get i).check w.space w.seg
  | .fork d l r,w => l.check b (w.cut d false) && r.check b (w.cut d true)

theorem Tree.pick {b : Book Region} {w : Zone} {t : Param} {x : ℝ}
    (hw : w.has t x) {p : Tree} (h : p.check b w) :
    ∃ i, ∃ z : Zone, z.has t x ∧ (b.get i).check z.space z.seg := by
  induction p generalizing w with
  | leaf i => exact ⟨i,w,hw,h⟩
  | fork d l r hl hr =>
    rw [check,Bool.and_eq_true] at h
    rcases Zone.split hw d with hh|hh
    · exact hl hh h.1
    · exact hr hh h.2

def Clear (s : Setup) (w : Zone) :=
  ∀ {L : Layout 7} {F : Fan L s.n} {ρ : ℂ} {t : Param} {x : ℝ},
    Actual s F ρ t x → w.has t x → False

theorem certified {s : Setup} {w : Zone} (b : Book Sheet) (p : Tree)
    (ht : Complete s.n (table s.n))
    (h : b.all (Sheet.check s)) (hp : p.check (b.map (Sheet.region s)) w) : Clear s w := by
  intro L F ρ t x f hw
  obtain ⟨i,z,hz,hg⟩ := Tree.pick hw hp
  rw [Book.get_map] at hg
  exact Sheet.exclude f hz.1 ht hz.2 (Book.get_all h i) hg

theorem combine {s : Setup} {w : Zone} (d : AxisId)
    (hl : Clear s (w.cut d false)) (hr : Clear s (w.cut d true)) : Clear s w := by
  intro L F ρ t x f hw
  exact (Zone.split hw d).elim (hl f) (hr f)

end Hepta.Arc

