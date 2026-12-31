module

public import Poly.SectorCross

@[expose] public section

/-! The list of admissible intersections only depends on the ordered
pair of orientation counts of each state. -/
namespace Poly.Lift.Restrict
namespace Check

abbrev Counts := ℕ × ℕ
abbrev Edge := State × State

def counts (U : State) : Counts := (count U false,count U true)

def classes (K : Kind) : List Counts := ((states K).map counts).eraseDups

def join (p q : Counts) : Counts := (p.1+q.2,p.2+q.1)

def lines (K : Kind) : List Counts :=
  let C := classes K
  (C.flatMap fun p => C.map (join p)).eraseDups

def crosses (K : Kind) : List Cross :=
  let C := lines K
  (C.flatMap fun p => ((C.map (cross p)).filter (admissible K))).eraseDups

variable {U V : State} {K : Kind} {D : Field} {r α : ℝ}

theorem mem_classes (hu : U ∈ states K) : counts U ∈ classes K := by
  rw [classes,List.mem_eraseDups]
  exact List.mem_map.mpr ⟨_,hu,rfl⟩

theorem mem_lines (hu : U ∈ states K) (hv : V ∈ states K) : line U V ∈ lines K := by
  rw [lines,List.mem_eraseDups,List.mem_flatMap]
  exact ⟨_,mem_classes hu,List.mem_map.mpr ⟨_,mem_classes hv,rfl⟩⟩

theorem candidate (hp : Parameter D r α) (he : Extra K r) (hs : ∀ i, D i ∈ states K) :
    ∃ c ∈ crosses K, ∀ i, belongs c (line (D i) (D (i+1))) = true := by
  obtain ⟨i,j,hc,hh⟩ := cross_exists hp he
  refine ⟨_,?_,hh⟩
  rw [crosses,List.mem_eraseDups,List.mem_flatMap]
  exact ⟨_,mem_lines (hs i) (hs (i+1)),List.mem_filter.mpr
    ⟨List.mem_map.mpr ⟨_,mem_lines (hs j) (hs (j+1)),rfl⟩,hc⟩⟩

end Check
end Poly.Lift.Restrict
