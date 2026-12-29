module
public import Hepta.PetalJoin
public import Hepta.Twelve
public import Hepta.Join01
public import Hepta.Join03
public import Hepta.Join06
public import Hepta.Join11
public import Hepta.Join15
public import Hepta.Join17
public import Hepta.Petal6_01
public import Hepta.Petal6_02
public import Hepta.Petal6_04
public import Hepta.Petal6_05
public import Hepta.Petal6_06
public import Hepta.Petal6_08
public import Hepta.Petal6_10
public import Hepta.Petal6_11
public import Hepta.Petal6_12
public import Hepta.Petal6_13
public import Hepta.Petal6_16
public import Hepta.Petal6_17
public import Hepta.Petal6_18
public import Hepta.Petal6_19
public import Hepta.Petal6_20

@[expose] public section
noncomputable section
namespace Hepta.Petal
open Complex
open scoped ComplexConjugate


open Q42 Pack

def angles : List ℕ := [1,2,4,5,6,8,10,11,12,13,16,17,18,19,20]
def centers : List ℕ := [5,6,8,41]

theorem all_six (a : ℕ) (h : a ∈ angles) : Block ⟨6,7,a⟩ := by
  simp only [angles,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact blocked6_01
  · exact blocked6_02
  · exact blocked6_04
  · exact blocked6_05
  · exact blocked6_06
  · exact blocked6_08
  · exact blocked6_10
  · exact blocked6_11
  · exact blocked6_12
  · exact blocked6_13
  · exact blocked6_16
  · exact blocked6_17
  · exact blocked6_18
  · exact blocked6_19
  · exact blocked6_20

theorem not_six {z : ℂ} {L : Layout 7} {i : ℕ} (hz : IsPrimitiveRoot z 42)
    (hi : i ∈ centers) (ha : Arrangement L 6 (z^7) (z^i)) : False := by
  obtain ⟨u,hu,ρ,h,rfl⟩ := locate hz
  have ht : ∀ k ∈ reps, folded (k*7) = 7 ∧ ∀ j ∈ centers, folded (k*j) ∈ angles :=
    by decide +kernel
  rw [← pow_mul,← pow_mul] at ha
  exact rule_out h (.inl rfl) (ht u hu).1 (all_six _ ((ht u hu).2 _ hi)) ha

theorem six_done (i : ℕ) (hi : i ∈ [1,3,6,11,15,17]) : Blocked (row42 i) := by
  intro L z h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl|rfl
  · exact not_six h.prim (i:=6) (by decide) (arrange h (fit01 h) (by decide +kernel))
  · exact not_six h.prim (i:=8) (by decide) (arrange h (fit03 h) (by decide +kernel))
  · exact not_six h.prim (i:=5) (by decide) (arrange h (fit06 h) (by decide +kernel))
  · exact not_six h.prim (i:=6) (by decide) (arrange h (fit11 h) (by decide +kernel))
  · exact not_six h.prim (i:=41) (by decide) (arrange h (fit15 h) (by decide +kernel))
  · exact not_six h.prim (i:=8) (by decide) (arrange h (fit17 h) (by decide +kernel))

def six_left : List ℕ := [19,20,22,23,24,25]

theorem residual {L : Layout 7} (hp : L.Period 42) :
    ∃ (L' : Layout 7) (z : ℂ) (i : ℕ), i ∈ six_left ∧ Pose L' z (row42 i) := by
  obtain ⟨T,z,i,hi,h⟩ := Pack.twelve hp
  have hs : Pack.remaining = [1,3,6,11,15,17] ++ six_left := rfl
  rw [hs,List.mem_append] at hi
  exact hi.elim (fun e => (six_done _ e h).elim) (fun e => ⟨T,z,i,e,h⟩)

end Hepta.Petal
