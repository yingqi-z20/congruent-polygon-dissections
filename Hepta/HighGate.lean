module
public import Hepta.HighChord

@[expose] public section
noncomputable section
namespace Hepta.Mirror.Hub
open Complex Jet
open scoped ComplexConjugate

open Gr Finset
variable (M : Hub) {j k : ℕ}


open Q42 Set

def pair (p : ℂ) := p∈M.L.part 0 ∨ p∈M.L.part 1
def cluster (p : ℂ) := p∈M.L.part 2 ∨ p∈M.L.part 3 ∨ p∈M.L.part 4

theorem together (hp : M.pair 1) (i : Fin 5) (hi : i=0 ∨ i=1) : 1∈M.L.part i := by
  have hm (z) : M.L.f 0 z=1 ↔ M.L.f 1 z=1 := by
    rw [M.paired]
    constructor
    · intro e;rw [e,map_one]
    · intro e;rw [←conj_conj (M.L.f 0 z),e,map_one]
  rcases hp with ⟨z,hz,he⟩|⟨z,hz,he⟩ <;> rcases hi with rfl|rfl
  · exact ⟨z,hz,he⟩
  · exact ⟨z,hz,(hm z).mp he⟩
  · exact ⟨z,hz,(hm z).mpr he⟩
  · exact ⟨z,hz,he⟩

theorem packed {p : ℂ} (hp : p∈Hepta.frame 7 1) (hn : ¬ M.pair p) : M.cluster p := by
  obtain ⟨i,hi⟩ := M.L.covered hp
  fin_cases i
  · exact (hn (.inl hi)).elim
  · exact (hn (.inr hi)).elim
  · exact .inl hi
  · exact .inr (.inl hi)
  · exact .inr (.inr hi)

theorem away {ρ : ℂ} (h : Compass ρ) (hp : M.pair 1) : ¬M.pair (ρ^18) := by
  rintro (ha|ha)
  · exact (lt_irrefl _) (M.no_diameter h 0 ha (M.together hp 0 (.inl rfl)))
  · exact (lt_irrefl _) (M.no_diameter h 1 ha (M.together hp 1 (.inr rfl)))

theorem gate {ρ : ℂ} (h : Compass ρ) :
    (¬M.pair 1 ∧ M.cluster 1) ∨ (¬M.pair (ρ^18) ∧ M.cluster (ρ^18)) := by
  by_cases hh : M.pair 1
  · have hp : ρ^18 ∈ Hepta.frame 7 1 :=
      subset_convexHull ℝ _ (show (ρ^18)^7=(1:ℂ)^7 by rw [one_pow]; exact h.corner 3)
    exact .inr ⟨M.away h hh,M.packed hp (M.away h hh)⟩
  exact .inl ⟨hh,M.packed (subset_convexHull ℝ _ (show (1:ℂ)^7=(1:ℂ)^7 from rfl)) hh⟩

theorem three_points {p : ℂ} (hp : M.cluster p) :
    ∃ z ∈ M.L.P, ‖z‖=‖p-M.c‖ := by
  have he (u : Circle) (z : ℂ) (hh : M.c + (u:ℂ)*z=p) : ‖z‖=‖p-M.c‖ := by
    rw [← hh,add_sub_cancel_left,norm_mul,Circle.norm_coe,one_mul]
  rcases hp with ⟨z,hz,rfl⟩|⟨z,hz,hp⟩|⟨z,hz,hp⟩
  · exact ⟨z,hz,he M.a z (M.left z).symm⟩
  · exact ⟨z,hz,he M.b z ((M.right z).symm.trans hp)⟩
  · refine ⟨z,hz,?_⟩
    rw [←hp,M.third]
    cases M.rev <;> simp

end Hepta.Mirror.Hub

