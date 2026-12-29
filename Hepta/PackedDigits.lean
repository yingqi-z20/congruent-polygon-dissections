module
public import Hepta.PackedOps

@[expose] public section
namespace Hepta.Offset.Dual.Packed
open Q42 Petal Arc

set_option maxHeartbeats 2000000

/-- The representation of a single affine form. -/
def code (a c x y e : ℤ) : ℤ := a + B^3*c + B^6*x + B^9*y + B^12*e
def row (r : Row) := code r.a r.c r.x r.y r.e
def quad (q : Quad) := row q.l + B*row q.m + B^2*row q.r

def grid (q : Quad) : List ℤ :=
  [q.l.a,q.m.a,q.r.a,q.l.c,q.m.c,q.r.c,q.l.x,q.m.x,q.r.x,
    q.l.y,q.m.y,q.r.y,q.l.e,q.m.e,q.r.e]

/-- Biasing all fifteen signed coefficients gives ordinary base-B digits. -/
def repr : List ℤ → ℤ
  | [] => 0
  | a::l => (a+half)+B*repr l

def Small (l : List ℤ) := ∀ a ∈ l, |a| < (half:ℤ)

theorem base_eq : (base:ℤ) = B := by decide +kernel
theorem base_pos : (0:ℕ)<base := by decide +kernel
theorem double_half : 2 * half = base := by decide +kernel

theorem repr_grid (q : Quad) : repr (grid q) = quad q + shift := by
  have bias : repr (List.replicate 15 0) = shift := by decide +kernel
  rw [← bias]
  simp only [grid,repr,quad,row,code,List.replicate_succ,List.replicate_zero]
  ring

theorem Small.head {a : ℤ} {l} (h : Small (a::l)) : 0 ≤ a+half ∧ a+half < B := by
  have ha := abs_lt.mp (h a (List.mem_cons_self ..))
  have hb : (2:ℤ) * half = B := by decide +kernel
  omega

theorem Small.tail {a : ℤ} {l} (h : Small (a::l)) : Small l :=
  fun x hx => h x (List.mem_cons_of_mem _ hx)

theorem Small.nonneg {l} (h : Small l) : 0 ≤ repr l := by
  induction l with
  | nil => simp [repr]
  | cons a l ih =>
    exact add_nonneg (Small.head h).1 (mul_nonneg (by decide : 0≤B) (ih (Small.tail h)))

theorem split_repr {a : ℤ} {l} (h : Small (a::l)) :
    (repr (a::l)).toNat = (a+half).toNat + base*(repr l).toNat := by
  have ht := Small.nonneg (Small.tail h)
  have hp : 0≤B := by decide
  rw [repr,Int.toNat_add (Small.head h).1 (mul_nonneg hp ht),Int.toNat_mul hp ht]
  rfl

def digit (n i : ℕ) := ((n >>> (112*i)) % base : ℕ)

theorem digit_repr {l} (h : Small l) {i : ℕ} (hi : i < l.length) :
    (digit (repr l).toNat i : ℤ) = l.getD i 0 + half := by
  induction l generalizing i with
  | nil => simp at hi
  | cons a l ih =>
    have ha := Small.head h
    have hb : (a+half).toNat < base := by have := base_eq; omega
    cases i with
    | zero =>
      simp only [digit, mul_zero, Nat.shiftRight_zero,List.getD_cons_zero]
      rw [split_repr h,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hb,Int.toNat_of_nonneg ha.1]
    | succ i =>
      have hs : (repr (a::l)).toNat >>> 112 = (repr l).toNat := by
        rw [Nat.shiftRight_eq_div_pow,show 2^112=base from rfl,split_repr h,
          Nat.add_mul_div_left _ _ base_pos,Nat.div_eq_of_lt hb,zero_add]
      rw [digit, Nat.mul_succ, Nat.add_comm (112*i) 112, Nat.shiftRight_add, hs,
        List.getD_cons_succ]
      exact ih (Small.tail h) (by simpa using hi)

end Hepta.Offset.Dual.Packed
