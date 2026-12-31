module

public import TrianglePieces.Diagram
public import Poly.TriGridBisect

@[expose] public section

/-! Halving a symmetric chain of triangles. Reflected pairs contribute one
whole triangle per half. Only a fixed middle triangle needs a median. -/
noncomputable section
namespace Poly.Pieces
open Set Hepta TriGrid
open scoped Classical

variable {n k d t : ℕ} {P : Set ℂ}

structure SymFan (P : Set ℂ) (d : ℕ) where
  a : ℂ
  u : ℕ → ℂ
  g : Iso
  fix : g a = a
  rev : ∀ i j, i+j = d → g (u i) = u j
  thick : ∀ i : Fin d, (interior (tri a (u i.val) (u (i.val+1)))).Nonempty
  tile : Tiling P (fun i : Fin d => tri a (u i.val) (u (i.val+1)))

namespace SymFan

variable (S : SymFan P d)

def cell (i : Fin d) : Tri := ⟨S.a, S.u i.val, S.u (i.val+1), S.thick i⟩

private def index (i : Fin ((d+1)/2)) (b : Bool) : Fin d :=
  if b then ⟨d-1-i.val,by omega⟩ else ⟨i.val,by omega⟩

private theorem distinct {i j : Fin ((d+1)/2)} (hne : i ≠ j) (b c : Bool) :
    index i b ≠ index j c := by
  intro h
  have he := congrArg Fin.val h
  cases b <;> cases c <;> simp [index] at he <;> omega

private def pair (i : Fin ((d+1)/2)) : Set ℂ :=
  ⋃ b, (S.cell (index i b)).body

private theorem pairs_tile : Tiling P S.pair := by
  constructor
  · have h : (⋃ j, (S.cell j).body) = P := S.tile.cover
    refine Eq.trans ?_ h
    apply le_antisymm
    · exact iUnion_subset fun i => iUnion_subset fun b =>
        subset_iUnion (fun j => (S.cell j).body) (index i b)
    · apply iUnion_subset
      intro j
      by_cases hle : 2*j.val+1 ≤ d
      · let i : Fin ((d+1)/2) := ⟨j.val,by omega⟩
        refine subset_iUnion_of_subset i (subset_iUnion_of_subset false ?_)
        exact Set.Subset.rfl
      · let i : Fin ((d+1)/2) := ⟨d-1-j.val,by omega⟩
        refine subset_iUnion_of_subset i (subset_iUnion_of_subset true ?_)
        have e : index i true = j := Fin.ext (by simp [index,i]; omega)
        rw [e]
  · intro i j hne
    exact disjoint_interiors_iUnion
      (fun b => (S.cell (index i b)).cell.body.closed)
      (fun c => (S.cell (index j c)).cell.body.closed)
      (fun b c => S.tile.apart (distinct hne b c))

private theorem split_pair (i : Fin ((d+1)/2)) :
    ∃ T : Tri, Tiling (S.pair i) (fun b : Bool => select S.g b '' T.body) := by
  let j := index i false
  let l := index i true
  have e : j.val + l.val + 1 = d := by simp [j,l,index]; omega
  by_cases h : j = l
  · rw [← h] at e
    obtain ⟨ht,hc⟩ := halves_tile (S.thick j) S.g S.fix
      (S.rev _ _ (by omega)) (S.rev _ _ (by omega))
    refine ⟨⟨S.a,S.u j.val,midpoint ℝ (S.u j.val) (S.u (j.val+1)),ht⟩,?_⟩
    have eq (b : Bool) : index i b = j := by cases b; rfl; exact h.symm
    simp only [pair,eq,iUnion_const]
    exact hc
  · refine ⟨S.cell j,?_⟩
    have eq (b : Bool) : select S.g b '' (S.cell j).body = (S.cell (index i b)).body := by
      cases b
      · change (IsometryEquiv.refl ℂ) '' (S.cell j).body = (S.cell j).body
        exact image_id _
      · change S.g '' (S.cell j).body = (S.cell l).body
        simp only [cell,Tri.body,tri,iso_hull,image_insert_eq,image_singleton,S.fix,
          S.rev j.val (l.val+1) (by omega), S.rev (j.val+1) l.val (by omega)]
        rw [Set.pair_comm (S.u (l.val+1))]
    simp_rw [eq]
    refine ⟨rfl,?_⟩
    intro b c hbc
    apply S.tile.apart
    cases b <;> cases c
    · exact (hbc rfl).elim
    · exact h
    · exact Ne.symm h
    · exact (hbc rfl).elim

theorem bisect :
    ∃ (Q : Set ℂ) (T : Fin ((d+1)/2) → Tri),
      Tiling Q (fun i => (T i).body) ∧ Tiling P (fun b : Bool => select S.g b '' Q) := by
  choose T ht using S.split_pair
  let Q := ⋃ i, (T i).body
  have hp := S.pairs_tile.bind (B := fun i b => select S.g b '' (T i).body) ht
  refine ⟨Q,T,⟨rfl,?_⟩,?_⟩
  · intro i j h
    have hh := hp.apart (show (i,false) ≠ (j,false) from fun e => h (congrArg Prod.fst e))
    change Disjoint (interior (id '' (T i).body)) (interior (id '' (T j).body)) at hh
    simpa only [image_id] using hh
  · simp only [Q,image_iUnion]
    apply Tiling.group (B := fun b i => select S.g b '' (T i).body)
    · exact hp.reindex (Equiv.prodComm _ _)
    · intro b i
      exact ((region_cell (T i).cell).image _).closed

end SymFan

end Poly.Pieces
