module
public import Hepta.FineValid

@[expose] public section
namespace Hepta.Fine
open Petal

def finish (n : ℕ) (r : Bool) (v : List ℕ) :=
  (v.filter (fun q => n==0 || (allowed n 0 r q && allowed n (n-1) r q))).map
    (fun q => (q,value n q r))

theorem concat (n : ℕ) : options n =
    finish n false (grow n false n) ++ finish n true (grow n true n) := by
  simp [options,finish]

def group (_n : ℕ) (b : Bits) (v : List Entry) (k : Bool) (i w : ℕ) :=
  (List.range w).all fun j =>
    b.col k (i+j)==packColumn (fun r => (if k then r.2 else r.1).testBit (i+j)) v

theorem groups {n : ℕ} {b : Bits} {v : List Entry} (h : options n=v)
    (h₀ : b.all=packColumn (fun _ => true) v)
    (h₁ : group n b v false 0 n) (h₂ : group n b v false n n)
    (h₃ : group n b v true 0 n) : Valid n b := by
  simp only [group,List.all_eq_true,List.mem_range,beq_iff_eq,zero_add] at h₁ h₂ h₃
  unfold Valid column full
  rw [h]
  refine ⟨h₀,?_,h₃⟩
  intro j hj
  by_cases hh : j<n
  · exact h₁ _ hh
  have he := h₂ (j-n) (by omega)
  rw [Nat.add_sub_of_le (by omega)] at he
  exact he

end Hepta.Fine
