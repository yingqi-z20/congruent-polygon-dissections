module

public import Poly.HexStripWord

@[expose] public section

/-! The normalized octagon word has the prescribed profile. -/
namespace Poly.HexStrip.Rows.OddData

variable {k m : ℕ} {R : Rows 4 k m} {D : R.PerpData} (O : OddData D)

theorem count (c : Dir) : O.word.count c =
    ∑ l, if R.offset l = c then O.a l else 0 := by
  rw [word,List.count_flatMap,← List.ofFn_eq_map,List.sum_ofFn]
  simp [List.count_replicate]

theorem profile : Profile O.word := by
  rw [Profile,O.count,O.count,O.count]
  refine ⟨?_,O.across,O.around⟩
  intro c hc
  obtain ⟨l,_,hl⟩ := List.mem_flatMap.mp hc
  exact (List.mem_replicate.mp hl).2 ▸ O.nonzero l

end Poly.HexStrip.Rows.OddData
