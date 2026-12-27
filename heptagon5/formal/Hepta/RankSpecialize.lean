module
public import Hepta.RankDiagram

@[expose] public section
noncomputable section
namespace Hepta.Height
open Matrix Module Function

/-! Rank can only decrease under specialization. -/
variable {K R I J : Type*} [Field K] [CommRing R] [Fintype I] [Fintype J]

omit [Fintype I] in
theorem select_columns (A : Matrix I J K) :
    ∃ e : Fin A.rank → J, (A.submatrix id e).rank = A.rank := by
  classical
  obtain ⟨κ,j,hj,he,hli⟩ := exists_linearIndependent' K A.col
  let : Fintype κ := Fintype.ofInjective j hj
  have hc : Fintype.card κ = A.rank := by
    rw [← A.finrank_span_range_col,← he,finrank_span_eq_card hli]
  let v := (Fintype.equivFinOfCardEq hc).symm
  refine ⟨j ∘ v,?_⟩
  have hi : LinearIndependent K (A.submatrix id (j ∘ v)).col := hli.comp v v.injective
  rw [← finrank_span_range_col,finrank_span_eq_card hi,Fintype.card_fin]

theorem full_minor (A : Matrix I J K) :
    ∃ (r : Fin A.rank → I) (c : Fin A.rank → J), (A.submatrix r c).det ≠ 0 := by
  obtain ⟨c,hc⟩ := select_columns A
  let B := (A.submatrix id c)ᵀ
  have hb : B.rank = A.rank := (rank_transpose _).trans hc
  have hx : ∃ r : Fin A.rank → I, (B.submatrix id r).rank = A.rank := by
    exact (congrArg (fun n => ∃ r : Fin n → I, (B.submatrix id r).rank = n) hb).mp (select_columns B)
  obtain ⟨r,hr⟩ := hx
  have ht : (A.submatrix r c).rank = Fintype.card (Fin A.rank) := by
    rw [Fintype.card_fin,← Matrix.rank_transpose]
    exact hr
  exact ⟨r,c,((isUnit_iff_isUnit_det _).mp (mulVec_surjective_iff_isUnit.mp
    (mulVec_surjective_iff_rank_eq_card.mpr ht))).ne_zero⟩

theorem specialize_rank (A : Matrix I J R) {E : Type*} [Field E] (f : R →+* E)
    (hf : Injective f) (g : R →+* K) : (A.map g).rank ≤ (A.map f).rank := by
  obtain ⟨r,c,h⟩ := full_minor (A.map g)
  have hn : (A.submatrix r c).det ≠ 0 := by
    intro e
    exact h ((g.map_det (A.submatrix r c)).symm.trans (by rw [e,map_zero]))
  have h' : ((A.map f).submatrix r c).det ≠ 0 := by
    intro e
    exact hn (hf ((f.map_det (A.submatrix r c)).trans (e.trans (map_zero f).symm)))
  have hu := (A.map f).rank_submatrix_le r c
  rw [rank_of_det_ne_zero h',Fintype.card_fin] at hu
  exact hu

end Hepta.Height
