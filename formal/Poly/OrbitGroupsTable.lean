module

public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.Fin.Basic

@[expose] public section

/-! A tiny exact test for three groups on a hexagon. Four coordinate
bounds and two comparisons suffice for the necessary lists. -/

namespace Poly.OrbitGroups

/-- Possible sorted triples left by the numerical test, except for
(1,12,12) which is ruled out geometrically. Feasibility is not claimed. -/
def table : ℕ → List (ℕ × ℕ × ℕ)
  | 11 => [(1,4,6),(2,3,6),(2,4,5),(3,4,4)]
  | 13 => [(1,1,11),(1,2,10),(1,3,9),(1,4,8),(1,5,7),(1,6,6),(2,5,6),(3,4,6)]
  | 17 => [(1,4,12),(2,3,12)]
  | 19 => [(1,6,12),(2,5,12),(3,4,12)]
  | _ => []

/-- One witness with ax+by+cz=12. Once x and z are chosen, y is forced. -/
def test (a b c : ℕ) (p : ℕ → ℕ → ℕ → Bool) : Bool :=
  (List.range (12/a+1)).any fun x =>
    (List.range (12/c+1)).any fun z =>
      let y := (12-a*x-c*z)/b
      decide (a*x+b*y+c*z = 12) && p x y z

theorem test_of_row {a b c x y z : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (h : a*x+b*y+c*z = 12) {p : ℕ → ℕ → ℕ → Bool} (hp : p x y z = true) :
    test a b c p = true := by
  have hx : x ≤ 12/a := (Nat.le_div_iff_mul_le ha).mpr (by rw [Nat.mul_comm]; omega)
  have hz : z ≤ 12/c := (Nat.le_div_iff_mul_le hc).mpr (by rw [Nat.mul_comm]; omega)
  refine List.any_eq_true.mpr ⟨x,List.mem_range.mpr (by omega),List.any_eq_true.mpr
    ⟨z,List.mem_range.mpr (by omega),?_⟩⟩
  have he : (12-a*x-c*z)/b = y := by rw [show 12-a*x-c*z = b*y by omega,Nat.mul_div_cancel_left _ hb]
  simp [he,h,hp]

def passes (a b c : ℕ) : Bool :=
  let k := a+b+c
  test a b c (fun x _ _ => decide (k*x < 12)) &&
  test a b c (fun x _ _ => decide (12 < k*x)) &&
  test a b c (fun _ _ z => decide (k*z < 12)) &&
  test a b c (fun _ _ z => decide (12 < k*z)) &&
  test a b c (fun x y _ => decide (x < 2*y)) &&
  test a b c (fun x _ z => decide (x < 2*z))

set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 1000000 in
private theorem enumerate : ∀ a b c : Fin 13,
    let k := a.val+b.val+c.val
    0 < a.val → a ≤ b → b ≤ c → 11 ≤ k → k.Coprime 6 →
    passes a b c = true → (a.val,b.val,c.val) ∈ table k ∨
      a.val = 1 ∧ b.val = 12 ∧ c.val = 12 := by
  decide +kernel

theorem table_complete {a b c k : ℕ} (ha : 0 < a) (hab : a ≤ b)
    (hbc : b ≤ c) (hc : c ≤ 12) (hs : a+b+c = k)
    (hk : 11 ≤ k) (hcop : k.Coprime 6) (h : passes a b c = true) :
    (a,b,c) ∈ table k ∨ a = 1 ∧ b = 12 ∧ c = 12 := by
  subst k
  exact enumerate ⟨a,by omega⟩ ⟨b,by omega⟩ ⟨c,by omega⟩ ha hab hbc hk hcop h

theorem table_empty {k : ℕ} (hk : 19 < k) : table k = [] := by
  unfold table
  split <;> first | rfl | omega

end Poly.OrbitGroups
