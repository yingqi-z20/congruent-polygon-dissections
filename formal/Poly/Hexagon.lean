module

public import Poly.HexEvenPath
public import Poly.HexKuyanov
public import Poly.HexPlaneThree
public import Mathlib.Data.Nat.Squarefree

@[expose] public section

/-! Sufficient conditions for unrestricted hexagon dissections and a
necessary condition for an eventual negative answer. -/

namespace Poly
open Hepta Set HexPlane

theorem region_path_of_interior {P : Set ℂ} (h : Region P)
    (hp : IsPathConnected (interior P)) : IsPathConnected P := by
  obtain ⟨x,hx⟩ := hp.nonempty
  refine ⟨x,interior_subset hx,?_⟩
  obtain ⟨K,_,hK,he⟩ := h
  intro y hy
  obtain ⟨C,hc,hyC⟩ := mem_sUnion.mp (he ▸ hy : y ∈ ⋃₀ K)
  have hsub : C ⊆ P := he.symm ▸ subset_sUnion_of_mem hc
  have hC := hK C hc
  obtain ⟨z,hz⟩ := hC.thick
  have h₁ := hp.joinedIn x hx z (interior_mono hsub hz)
  have h₂ := (hC.body.convex.isPathConnected ⟨y,hyC⟩).joinedIn z (interior_subset hz) y hyC
  exact (h₁.mono interior_subset).trans (h₂.mono hsub)

theorem hexagon_five : Splits 6 5 := HexPacking.Print5.splits
theorem hexagon_seven : Splits 6 7 := HexPacking.Print7.splits
theorem hexagon_five_admits : Admits 6 5 :=
  (splits_iff_admits (by decide)).mp hexagon_five
theorem hexagon_seven_admits : Admits 6 7 :=
  (splits_iff_admits (by decide)).mp hexagon_seven

/-- Connectivity of the closed piece. The even family can have point contacts. -/
theorem hexagon_connected {k : ℕ} (hk : 0 < k)
    (hc : k = 1 ∨ 2 ∣ k ∨ 3 ∣ k ∨ ∃ s, 2 ≤ s ∧ s^2 ∣ k) :
    ∃ D : Dissection 6 k, IsPathConnected D.P := by
  by_cases he : 2 ∣ k
  · obtain ⟨m,rfl⟩ := he
    exact hexagon_even_connected (Nat.pos_of_mul_pos_left hk)
  have h : ThreeDissection k := hexagon_three_sufficient hk <| by
    rcases hc with h|h|h|h
    · exact .inl h
    · exact (he h).elim
    · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inr h))
  obtain ⟨D,hi,_⟩ := h
  exact ⟨D,region_path_of_interior D.shape hi⟩

/-- A sufficient condition only, with both fixed exceptional counts. -/
theorem hexagon_sufficient {k : ℕ} (hk : 0 < k)
    (hc : k = 1 ∨ k = 5 ∨ k = 7 ∨ 2 ∣ k ∨ 3 ∣ k ∨ ∃ s, 2 ≤ s ∧ s^2 ∣ k) :
    Splits 6 k := by
  rcases hc with h|rfl|rfl|h
  · exact ⟨(hexagon_connected hk (.inl h)).choose⟩
  · exact hexagon_five
  · exact hexagon_seven
  · exact ⟨(hexagon_connected hk (.inr h)).choose⟩

/-- No conclusion on the remaining squarefree cases coprime to six. -/
theorem hexagon_obstruction {k : ℕ} (hk : 0 < k) (h : ¬ Splits 6 k) :
    11 ≤ k ∧ k.Coprime 6 ∧ Squarefree k := by
  have hr : ¬ (k = 1 ∨ k = 5 ∨ k = 7 ∨ 2 ∣ k ∨ 3 ∣ k ∨ ∃ s, 2 ≤ s ∧ s^2 ∣ k) :=
    fun ht => h (hexagon_sufficient hk ht)
  simp only [not_or] at hr
  obtain ⟨h1,h5,h7,h2,h3,hs⟩ := hr
  refine ⟨by omega, ?_, ?_⟩
  · rw [show 6 = 2*3 by rfl, Nat.coprime_mul_iff_right]
    exact ⟨(Nat.prime_two.coprime_iff_not_dvd.mpr h2).symm,
      (Nat.prime_three.coprime_iff_not_dvd.mpr h3).symm⟩
  · refine Nat.squarefree_iff_prime_squarefree.mpr fun p hp hpp =>
      hs ⟨p, hp.two_le, ?_⟩
    rwa [sq]

theorem hexagon_admits {k : ℕ} (hk : 0 < k)
    (h : k < 11 ∨ ¬ k.Coprime 6 ∨ ¬ Squarefree k) : Admits 6 k := by
  apply (splits_iff_admits (by decide)).mp
  by_contra he
  obtain ⟨hl,hc,hs⟩ := hexagon_obstruction hk he
  exact h.elim (not_lt_of_ge hl) (fun hh => hh.elim (· hc) (· hs))

end Poly
