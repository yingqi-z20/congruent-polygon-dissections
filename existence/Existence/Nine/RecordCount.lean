module

public import Existence.Nine.RecordInventory

/-! The recorded lists account for every required endpoint. -/

@[expose] public section
noncomputable section
namespace Existence.Nine
open Table Record Data Finset
open Existence.Records

private theorem complete_src (n : ℕ) (v : ℕ → ℕ) (L : Segments)
    (hL : Chain keyEq (srcRec n (n+1) v) (0, (false, Z6.zero), SZ.zero) L)
    (hend : (last (0, (false, Z6.zero), SZ.zero) L).2.2.val = 0)
    (hcount : (∑ c ∈ range n, simple (v c)) + simple (v (n+1)) =
      (L.map Prod.fst).flatten.length)
    (hm : ∀ c < n, wM (v c) ≤ 8) (hm1 : wM (v n) ≤ 8) (hm2 : wM (v (n+1)) ≤ 8)
    (y : ℂ) : (∑ c ∈ range n, edges (v c) Z6.zero y) = edges (v (n+1)) Z6.zero y :=
  sub_eq_zero.mp (exhaustive _ _ (src_bound n v) L hL hend y _ _ hcount.le
    (src_total n v y hm hm1 hm2))

theorem records_src_of_chain (L : Segments)
    (hL : Chain keyEq (srcRec 10522 10523 TabV) (0, (false, Z6.zero), SZ.zero) L)
    (hend : (last (0, (false, Z6.zero), SZ.zero) L).2.2.val = 0)
    (hlen : (L.map Prod.fst).flatten.length = 72478)
    (hm : ∀ c < 10522, wM (TabV c) ≤ 8) (y : ℂ) :
    (∑ c ∈ range 10522, edges (TabV c) Z6.zero y) = edges (TabV 10523) Z6.zero y := by
  have hc := src_inventory
  rw [Nat.add_eq, inventory_eq] at hc
  rw [← show 10522 + 1 = (10523 : ℕ) by rfl] at hc hL ⊢
  exact complete_src 10522 TabV L hL hend (Eq.trans hc hlen.symm) hm
    (by decide +kernel) (by decide +kernel) y

theorem records_tgt_of_chain (L : Segments)
    (hL : Chain keyEq (tgtRec 10522 24576 TabV TabW) (0, (false, Z6.zero), SZ.zero) L)
    (hend : (last (0, (false, Z6.zero), SZ.zero) L).2.2.val = 0)
    (hlen : (L.map Prod.fst).flatten.length = 838684)
    (hm : ∀ c < 10522, wM (TabV c) ≤ 8) (y : ℂ) :
    (∑ c ∈ range 10522, ∑ l ∈ range 18, (wA (TabW c) l : ℤ) * edges (TabV c) (labelV l) y) =
    24576 * edges (TabV 10522) Z6.zero y := by
  apply sub_eq_zero.mp
  have hc := tgt_inventory
  rw [Nat.add_eq, inventory_eq] at hc
  exact exhaustive _ _ (tgt_bound 10522 24576 TabV TabW) L hL hend y _ _ (hc.trans hlen.symm).le
    (tgt_total 10522 24576 TabV TabW y hm (by decide +kernel))

end Existence.Nine
