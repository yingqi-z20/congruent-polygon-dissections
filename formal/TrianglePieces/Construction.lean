module

public import TrianglePieces.VertexFan
public import TrianglePieces.Bisect
public import Poly.CommonCenter

@[expose] public section

/-! Explicit witnesses for the three cases of the minimum. -/
noncomputable section
namespace Poly.Pieces
open Set Hepta TriGrid Complex
open scoped ComplexConjugate Classical

variable {n k d t : ℕ} {P : Set ℂ}

/-- A tiling by k copies of one symmetric d-triangle fan. -/
def FanCover (n k d : ℕ) : Prop :=
  ∃ (P : Set ℂ) (f : Fin k → Iso),
    Tiling (frame n 1) (fun i => f i '' P) ∧ Nonempty (SymFan P d)

private theorem diagram_of_tilings {ι : Type} [Fintype ι] (f : ι → Iso)
    (h : Tiling (frame n 1) (fun i => f i '' P)) (T : Fin t → Tri)
    (hp : Tiling P (fun i => (T i).body)) (ht : 0 < t) (hk : Fintype.card ι = k) :
    Nonempty (Diagram n k t) := by
  let e := (Fintype.equivFinOfCardEq hk).symm
  have hs : Region P := hp.cover ▸ region_iUnion fun j => region_cell (T j).cell
  have hi := (T ⟨0,ht⟩).thick.mono (interior_mono (hp.sub ⟨0,ht⟩))
  exact ⟨⟨⟨P,fun i => f (e i),hs,hi,(h.reindex e).cover,(h.reindex e).apart⟩,T,hp⟩⟩

theorem FanCover.whole (h : FanCover n k d) (hd : 0 < d) :
    Nonempty (Diagram n k d) := by
  obtain ⟨P,f,hf,⟨S⟩⟩ := h
  exact diagram_of_tilings f hf S.cell S.tile hd (Fintype.card_fin _)

theorem FanCover.halves (h : FanCover n k d) (hd : 0 < d) :
    Nonempty (Diagram n (k*2) ((d+1)/2)) := by
  obtain ⟨P,f,hf,⟨S⟩⟩ := h
  obtain ⟨Q,T,hT,hQ⟩ := S.bisect
  exact diagram_of_tilings (fun ij : Fin k × Bool => (select S.g ij.2).trans (f ij.1))
    (TriGrid.refine hf hQ) T hT (by omega) (by simp)

private theorem reflect (hp : 0 < n) {l i j : ℕ} (he : i+j = l) :
    Common.sym n (true,Fundamental.idx hp l) (root n^i) = root n^j := by
  simp only [Common.sym_apply,ite_true,Fundamental.pow_idx]
  rw [← he,Nat.add_comm,pow_add,mul_assoc,Fundamental.root_mul_conj,mul_one]

/-- The fan from one vertex is preserved by conjugation. -/
theorem vertex_cover (hn : 3 ≤ n) : FanCover n 1 (n-2) := by
  have hp : 0 < n := by omega
  let g := Common.sym n (true,Fundamental.idx hp n)
  refine ⟨frame n 1,fun _ => IsometryEquiv.refl ℂ,?_,⟨⟨1,fun j => root n^(1+j),g,?_,
    fun i j h => reflect hp (by omega),fun i => (Winding.tri_cell (vertex_pos hn i)).thick,
    vertex_fan hn⟩⟩⟩
  · constructor
    · rw [iUnion_const]
      exact image_id _
    · exact fun i j hij => (hij (Subsingleton.elim i j)).elim
  · simp [g,Common.sym_apply,Fundamental.pow_idx,(root_primitive hp).pow_eq_one]

/-- Group d consecutive central sectors and rotate this block k times. -/
theorem central_cover (hn : 3 ≤ n) (he : n = k*d) : FanCover n k d := by
  have hp : 0 < n := by omega
  have hk : 0 < k := Nat.pos_of_dvd_of_pos ⟨d,he⟩ hp
  have hd : 0 < d := (Nat.mul_pos_iff_of_pos_left hk).mp (he ▸ hp)
  have hdn : d ≤ n := by rw [he]; exact Nat.le_mul_of_pos_left _ hk
  let e (j : Fin d) : Fin n := ⟨j.val,j.isLt.trans_le hdn⟩
  let A (j : Fin d) := sec n (e j)
  let P := ⋃ j, A j
  let g := Common.sym n (true,Fundamental.idx hp d)
  let f (i : Fin k) := Common.sym n (false,Fundamental.idx hp (i.val*d))
  have base (j : Fin d) : Cell (A j) := sector_cell hn _
  refine ⟨P,f,?_,⟨⟨0,fun j => root n ^ j,g,Common.sym_zero _,fun _ _ h => reflect hp h,
    fun j => (base j).thick,⟨rfl,?_⟩⟩⟩⟩
  · simp only [P,image_iUnion]
    apply Tiling.group (B := fun i j => f i '' A j) _ (fun i j =>
      ((region_cell (base j)).image (f i)).closed)
    apply (sector_tiling hn).relabel (fun i => (sector_cell hn i).thick) _ (by simp [he])
    intro i
    let b : Fin k := ⟨i.val/d,(Nat.div_lt_iff_lt_mul hd).mpr (he ▸ i.isLt)⟩
    let j : Fin d := ⟨i.val%d,Nat.mod_lt _ hd⟩
    have hj : b.val*d+(e j).val = i.val := by
      rw [Nat.mul_comm]
      exact Nat.div_add_mod _ _
    refine ⟨(b,j),?_⟩
    change f b '' sec n (e j) = sec n i
    rw [sec,sec,iso_hull,image_insert_eq,image_insert_eq,image_singleton]
    simp only [f,Common.sym_apply,
      Fundamental.pow_idx,Bool.false_eq_true,ite_false,mul_zero,← pow_add,← Nat.add_assoc,hj]
  · intro i j hij
    change Disjoint (interior (sec n (e i))) (interior (sec n (e j)))
    exact (sector_tiling hn).apart (show e i ≠ e j from
      fun h => hij (Fin.ext (congrArg (fun x : Fin n => x.val) h)))

end Poly.Pieces
