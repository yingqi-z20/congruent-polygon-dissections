module
public import Hepta.Case00
public import Hepta.Case02
public import Hepta.Case04
public import Hepta.Case05
public import Hepta.Case07
public import Hepta.Case08
public import Hepta.Case09
public import Hepta.Case10
public import Hepta.Case12
public import Hepta.Case13
public import Hepta.Case14
public import Hepta.Case16
public import Hepta.Case18
public import Hepta.Case21

@[expose] public section
namespace Hepta.Pack
open Complex Q42 Jet
open scoped ComplexConjugate


def remaining : List ℕ := [1,3,6,11,15,17,19,20,22,23,24,25]
def closed : List ℕ := [0,2,4,5,7,8,9,10,12,13,14,16,18,21]

theorem all_closed (i : ℕ) (hi : i ∈ closed) : Blocked (row42 i) := by
  simp only [closed,List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact blocked00
  · exact blocked02
  · exact blocked04
  · exact blocked05
  · exact blocked07
  · exact blocked08
  · exact blocked09
  · exact blocked10
  · exact blocked12
  · exact blocked13
  · exact blocked14
  · exact blocked16
  · exact blocked18
  · exact blocked21

theorem keep {L : Layout 7} {z : ℂ} {w : Run} (hw : w ∈ runs)
    (h : Pose L z w) : w ∈ remaining.map row42 := by
  have ha : ∀ w ∈ runs, w ∈ closed.map row42 ∨ w ∈ remaining.map row42 := by decide +kernel
  rcases ha w hw with hm|hm
  · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hm
    exact (all_closed i hi h).elim
  · exact hm

theorem twelve {L : Layout 7} (hp : L.Period 42) :
    ∃ (L' : Layout 7) (z : ℂ) (i : ℕ), i ∈ remaining ∧ Pose L' z (row42 i) := by
  obtain ⟨L',z,w,hw,h⟩ := Q42.canonical hp
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp (keep hw h)
  exact ⟨L',z,i,hi,h⟩

end Hepta.Pack
