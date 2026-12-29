module
public import Hepta.OffBits

@[expose] public section
namespace Hepta.Offset


open Bits

def links (e : Edge) (i : ℕ) :=
  (mark (fun r => rflBool (e.ask r) i),
   mark (fun r => rflBool (e.response r false) i || rflBool (e.response r true) i))
where
  rflBool (a b : ℕ) := a == b

def Edge.links (e : Edge) :=
  (List.range (match e.kind with | .j => 6 | _ => 2)).map (Offset.links e)

def gate : List (ℕ × ℕ) → ℕ → ℕ
  | [],_ => 0
  | (q,r)::l,m => if m &&& r = 0 then gate l m else q ||| gate l m

theorem gate_ok {t v : Row} {m i j : ℕ} {l : List (ℕ × ℕ)} (hp : (i,j)∈l)
    (ht : Sees t i) (hv : Sees v j) (hm : Sees v m) :
    Sees t (gate l m) := by
  induction l with
  | nil => contradiction
  | cons a l ih =>
    rcases List.mem_cons.mp hp with rfl|h
    · rw [gate,ite_eq_right (hm.and hv).ne]
      exact ht.or_left
    · obtain ⟨x,y⟩ := a
      rw [gate]
      split
      · exact ih h
      · exact (ih h).or_right

theorem edge_bound (e : Edge) {r : Row} (hr : r∈Row.table) (b : Bool) :
    e.response r b < (match e.kind with | .j => 6 | _ => 2) := by
  rw [Edge.response]
  cases e.kind
  · change r.v.a.toNat<2
    cases r.v.a <;> decide
  · change r.v.q.toNat<2
    cases r.v.q <;> decide
  have h := List.all_eq_true.mp Row.six _ hr
  have h' := List.all_eq_true.mp h 0 (by simp)
  exact of_decide_eq_true (List.all_eq_true.mp h' b (by cases b <;> simp))

def Edge.message (e : Edge) (m : ℕ) := gate e.links m

theorem Edge.send {e : Edge} {t v : Row} {m : ℕ} {b : Bool}
    (ht : t∈Row.table) (hv : Sees v m) (he : e.ask t = e.response v b) :
    Sees t (e.message m) := by
  have hh : Offset.links e (e.response v b) ∈ e.links :=
    List.mem_map.mpr ⟨_,List.mem_range.mpr (edge_bound e hv.1 b),rfl⟩
  unfold Offset.links at hh
  apply gate_ok hh _ _ hv
  · exact Sees.marked ht (beq_iff_eq.mpr he)
  · apply Sees.marked hv.1
    cases b <;> simp [Offset.links.rflBool]

end Hepta.Offset
