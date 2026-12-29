module
public import Hepta.FineLocal

@[expose] public section
namespace Hepta.Fine
open Petal

def checkCols (n : ℕ) (b : Bits) :=
  b.all==full n && (List.range (2*n)).all (fun j => b.col false j==column n false j) &&
    (List.range n).all (fun j => b.col true j==column n true j)

theorem valid_of_check {n : ℕ} {b : Bits} (h : checkCols n b) : Valid n b := by
  simp only [checkCols,Bool.and_eq_true,beq_iff_eq,List.all_eq_true,List.mem_range] at h
  exact ⟨h.1.1,h.1.2,h.2⟩

end Hepta.Fine
