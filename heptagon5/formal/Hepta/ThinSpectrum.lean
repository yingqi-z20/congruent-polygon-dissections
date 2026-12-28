module
public import Hepta.Separate28

@[expose] public section
noncomputable section
namespace Hepta.Mirror.Frame
open Complex Jet
open scoped ComplexConjugate

open Gr Finset
variable (F : Frame) {j k : ℕ}

/-- There is at most one additional Galois orbit of singular frequencies. -/
theorem narrow :
    ∃ n : ℕ, (n=21 ∨ n=28 ∨ n=42) ∧
      ∀ j, F.D.Sing j → ¬ F.D.agrees j → atOrder F.m j=n := by
  by_cases h : F.has 21
  · refine ⟨21,.inl rfl,fun j hj ha => ?_⟩
    rcases F.rare hj ha with e|e|e
    · exact e
    · exact (sep21_28 h ⟨j,hj,ha,e⟩).elim
    exact (sep21_42 h ⟨j,hj,ha,e⟩).elim
  by_cases k : F.has 28
  · refine ⟨28,.inr (.inl rfl),fun j hj ha => ?_⟩
    rcases F.rare hj ha with e|e|e
    · exact (h ⟨j,hj,ha,e⟩).elim
    · exact e
    exact (sep28_42 k ⟨j,hj,ha,e⟩).elim
  refine ⟨42,.inr (.inr rfl),fun j hj ha => ?_⟩
  rcases F.rare hj ha with e|e|e
  · exact (h ⟨j,hj,ha,e⟩).elim
  · exact (k ⟨j,hj,ha,e⟩).elim
  exact e

theorem thin : nullity (F.D.angular ℂ) ≤ 2*F.q + 12 := by
  obtain ⟨n,hn,h⟩ := F.narrow
  have hs : (modes F.m n).card ≤ 12 :=
    (modes_le F.mpos (show 0<n by omega)).trans (by rcases hn with rfl|rfl|rfl <;> decide)
  apply le_trans _ ((card_union_le ..).trans (Nat.add_le_add F.grid_size hs))
  apply F.D.upper_simple _ _ F.simple
  intro i hi
  rw [mem_union,F.grid_iff,mem_modes]
  exact or_iff_not_imp_left.mpr (h _ hi)

theorem arithmetic : F.m.totient ≤ 3*F.q + 18 := by
  have := F.D.four_modes F.realizes F.L.seven_dvd_order
  have := F.thin
  omega

theorem sharp (hh : ¬7 ∣ F.h) : F.m.totient ≤ 3*F.q := by
  have := F.D.four_modes F.realizes F.L.seven_dvd_order
  have := F.strict hh
  omega

theorem q_min : 2 ≤ F.q := by have := F.thin;have := F.floor;omega

end Hepta.Mirror.Frame

