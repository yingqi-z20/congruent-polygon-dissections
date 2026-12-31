module

public import Poly.Tiling

@[expose] public section

/-! Recover a tiling by closed cells from a multiplicity identity on a
dense set. Only the reference tiling needs to avoid its own seams. -/

noncomputable section
namespace Poly.Winding
open Set Hepta
open scoped Classical

variable {ι κ : Type*} [Fintype ι] [Fintype κ] {S : Set ℂ}
  {A : ι → Set ℂ} {B : κ → Set ℂ} {z : ℂ}

/-- Number of closed cells containing the point. It can exceed one on a seam. -/
def hits (A : ι → Set ℂ) (z : ℂ) : ℤ :=
  ∑ i, if z ∈ A i then (1:ℤ) else 0

private theorem hits_pos {i : ι} (hz : z ∈ A i) : 0 < hits A z := by
  have hs : (if z ∈ A i then (1:ℤ) else 0) ≤ hits A z :=
    Finset.single_le_sum (f := fun j => if z ∈ A j then (1:ℤ) else 0)
      (fun _ _ => by split <;> simp) (Finset.mem_univ i)
  rw [ite_eq_left hz] at hs
  exact lt_of_lt_of_le zero_lt_one hs

private theorem hits_zero (hz : z ∉ ⋃ i, A i) : hits A z = 0 :=
  Finset.sum_eq_zero fun i _ => ite_eq_right (fun hi => hz (mem_iUnion.mpr ⟨i,hi⟩))

private theorem hits_two {i j : ι} (hij : i ≠ j) (hi : z ∈ A i) (hj : z ∈ A j) :
    2 ≤ hits A z := by
  have hs := Finset.sum_le_sum_of_subset_of_nonneg
    (f := fun k => if z ∈ A k then (1:ℤ) else 0)
    (Finset.subset_univ ({i,j} : Finset ι)) (fun _ _ _ => by split <;> simp)
  rw [Finset.sum_pair hij,ite_eq_left hi,ite_eq_left hj] at hs
  exact hs

private theorem hits_le_one (ht : Tiling S B)
    (hz : z ∈ ⋂ j, (frontier (B j))ᶜ) : hits B z ≤ 1 := by
  have clean (j) (hj : z ∈ B j) : z ∈ interior (B j) :=
    by_contra fun hn => mem_iInter.mp hz j ⟨subset_closure hj,hn⟩
  by_cases h : z ∈ ⋃ j, B j
  · obtain ⟨j,hj⟩ := mem_iUnion.mp h
    unfold hits
    rw [Fintype.sum_eq_single j,ite_eq_left hj]
    intro i hij
    exact ite_eq_right fun hi => disjoint_left.mp (ht.apart hij) (clean i hi) (clean j hj)
  · rw [hits_zero h]
    decide

private theorem cover_sub (ha : ∀ i, Cell (A i)) (hb : ∀ j, Cell (B j))
    (hd : Dense {z | hits A z = hits B z}) : (⋃ i, A i) ⊆ ⋃ j, B j := by
  have hc := isClosed_iUnion_of_finite fun j => (hb j).body.closed
  apply iUnion_subset
  intro i
  have hi := (ha i).body
  have hcl : closure (interior (A i)) = A i :=
    (hi.convex.closure_interior_eq_closure_of_nonempty_interior hi.thick).trans hi.closed.closure_eq
  rw [← hcl]
  refine closure_minimal ?_ hc
  intro z hz
  by_contra hn
  obtain ⟨w,he,hw,hw'⟩ := hd.exists_mem_open (isOpen_interior.inter hc.isOpen_compl) ⟨z,hz,hn⟩
  exact (hits_pos (A := A) (i := i) (interior_subset hw)).ne'
    (he.trans (hits_zero hw'))

/-- The same multiplicities on a dense set force an exact cover with
disjoint interiors, even along the exceptional lines. -/
theorem tiling_of_hits (ha : ∀ i, Cell (A i)) (hb : ∀ j, Cell (B j))
    (ht : Tiling S B) (hd : Dense {z | hits A z = hits B z}) : Tiling S A := by
  constructor
  · exact (Subset.antisymm (cover_sub ha hb hd)
      (cover_sub hb ha (hd.mono fun _ he => Eq.symm he))).trans ht.cover
  · have hd' := hd.inter_of_isOpen_right (dense_off_boundaries (A := B)
      (fun j => (hb j).body.closed)) (isOpen_iInter_of_finite fun _ => isClosed_frontier.isOpen_compl)
    intro i j hij
    apply disjoint_left.mpr
    intro z hi hj
    obtain ⟨w,⟨he,hf⟩,hw,hw'⟩ := hd'.exists_mem_open
      (isOpen_interior.inter isOpen_interior) ⟨z,hi,hj⟩
    have h₂ := hits_two (A := A) hij (interior_subset hw) (interior_subset hw')
    have h₁ := hits_le_one ht hf
    change hits A w = hits B w at he
    omega

end Poly.Winding
