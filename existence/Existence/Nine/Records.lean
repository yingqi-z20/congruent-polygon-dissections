module

public import Existence.Nine.RecordCount
public import Existence.Nine.Data.SrcChain
public import Existence.Nine.Data.TgtChain

/-! The two symmetrized winding identities, evaluated at any point. -/

@[expose] public section
noncomputable section

namespace Existence.Nine
open Table Data Finset

set_option maxRecDepth 6000 in
theorem records_src (hm : ∀ c < 10522, wM (TabV c) ≤ 8) (y : ℂ) :
    (∑ c ∈ range 10522, edges (TabV c) Z6.zero y) = edges (TabV 10523) Z6.zero y :=
  records_src_of_chain srcSegs srcChain (by rfl) srcCount hm y

set_option maxRecDepth 6000 in
theorem records_tgt (hm : ∀ c < 10522, wM (TabV c) ≤ 8) (y : ℂ) :
    (∑ c ∈ range 10522, ∑ l ∈ range 18, (wA (TabW c) l : ℤ) * edges (TabV c) (labelV l) y) =
    24576 * edges (TabV 10522) Z6.zero y :=
  records_tgt_of_chain tgtSegs tgtChain (by rfl) tgtCount hm y

end Existence.Nine
