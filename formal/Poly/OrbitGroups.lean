module

public import Poly.OrbitGroupsTriple

@[expose] public section

/-! Numbers of groups under the symmetries of the outer polygon,
as in `hexagon/orbits.zh.md`. No connectedness or hypothesis on the
relative placements of different groups is required. -/

noncomputable section
namespace Poly.OrbitGroups
open Hepta
open scoped Classical

variable {n k : ℕ}

def sizeAt (D : Dissection n k) (i : Fin k) : ℕ := Fintype.card {j // Same D j i}

private theorem labelled {D : Dissection n k} {r : ℕ} (h : count D = r) :
    ∃ A : Grouping D r, ∀ i j, A.label i = A.label j ↔ Same D i j := by
  subst r
  exact ⟨canonical D,canonical_eq D⟩

private theorem size_eq {D : Dissection n k} {r : ℕ} {A : Grouping D r}
    (h : ∀ i j, A.label i = A.label j ↔ Same D i j) (i) :
    A.size (A.label i) = sizeAt D i :=
  Fintype.card_congr (Equiv.subtypeEquivRight (fun j => h j i))

theorem size_le (D : Dissection n k) (hn : 3 ≤ n) (i) : sizeAt D i ≤ 2*n := by
  rw [← size_eq (canonical_eq D)]
  exact (canonical D).size_le hn _

/-- The general bound holds already from n = 3 onwards. -/
theorem three_le (D : Dissection n k) (hn : 3 ≤ n) (hk : n+2 < k)
    (hc : k.Coprime (2*n)) : 3 ≤ count D :=
  (canonical D).three_le hn hk hc

theorem four_le (D : Dissection 6 k) (hk : 19 < k) (hc : k.Coprime 6) :
    4 ≤ count D :=
  (canonical D).four_le hk hc

/-- Representatives of the three different groups in a hexagon, with
their sizes in one of the listed triples. These are necessary conditions. -/
theorem triples (D : Dissection 6 k) (hk : 11 ≤ k) (hc : k.Coprime 6)
    (h : count D = 3) :
    ∃ i j l : Fin k, ¬ Same D i j ∧ ¬ Same D i l ∧ ¬ Same D j l ∧
      (sizeAt D i,sizeAt D j,sizeAt D l) ∈ table k := by
  obtain ⟨A,ha⟩ := labelled h
  obtain ⟨i,j,l,hij,hil,hjl,ht⟩ := A.triples hk hc
  refine ⟨A.rep i,A.rep j,A.rep l,?_,?_,?_,?_⟩
  · simpa only [← ha,A.label_rep] using hij
  · simpa only [← ha,A.label_rep] using hil
  · simpa only [← ha,A.label_rep] using hjl
  · simpa only [← size_eq ha,A.label_rep] using ht

/-- For 17 or 19 pieces, a three-group solution requires an entire orbit
of twelve distinct copies. -/
theorem full_of_three (D : Dissection 6 k) (hk : k = 17 ∨ k = 19) (h : count D = 3) :
    ∃ i : Fin k, sizeAt D i = 12 ∧
      ∀ g : Iso, g '' frame 6 1 = frame 6 1 → ∃ j, g '' D.part i = D.part j := by
  have hc : k.Coprime 6 := by rcases hk with rfl|rfl <;> decide
  obtain ⟨i,j,l,_,_,_,ht⟩ := triples D (by omega) hc h
  have hl : sizeAt D l = 12 := by
    rcases hk with rfl|rfl <;> simp [table] at ht <;> omega
  refine ⟨l,hl,fun g hg => ?_⟩
  rw [← size_eq (canonical_eq D)] at hl
  obtain ⟨j,_,hj⟩ := (canonical D).full_image (by decide) hl hg
  exact ⟨j,hj⟩

end Poly.OrbitGroups
