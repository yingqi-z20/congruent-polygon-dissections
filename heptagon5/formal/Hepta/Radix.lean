module
public import Hepta.Shadow

@[expose] public section
namespace Hepta.High
open Complex
open scoped ComplexConjugate


structure Rad where
  num : ℤ
  size : ℕ
  den : ℕ

namespace Rad

def lit (i : ℤ) : Rad := ⟨i,i.natAbs,1⟩

def power (N j : ℕ) : Rad := ⟨(N^(j%42)%modulus N:ℕ),1,1⟩

def neg (a : Rad) : Rad := ⟨-a.num,a.size,a.den⟩

def plus (a b : Rad) : Rad :=
  let d := Nat.lcm a.den b.den
  let u := d/a.den
  let v := d/b.den
  ⟨u*a.num+v*b.num,u*a.size+v*b.size,d⟩

def times (N : ℕ) (a b : Rad) : Rad :=
  ⟨(a.num*b.num)%(modulus N:ℤ),a.size*b.size,a.den*b.den⟩

def divide (a : Rad) (k : ℕ) : Rad := ⟨a.num,a.size,a.den*k⟩

def test (N : ℕ) (a : Rad) : Bool :=
  decide (12*a.size < N) && a.num%(modulus N:ℤ) == 0

def Ok (z : ℂ) (N : ℕ) (a : Rad) (x : ℂ) : Prop :=
  a.den ≠ 0 ∧ Shadow z N ((a.den:ℂ)*x) (a.num:Res N) a.size

namespace Ok
variable {z x y : ℂ} {N k : ℕ} {a b : Rad}

theorem lit (i : ℤ) : Ok z N (.lit i) i := by
  refine ⟨one_ne_zero,?_⟩
  simpa only [Rad.lit,Nat.cast_one,one_mul] using Shadow.int (z:=z) (N:=N) i

theorem zero : Ok z N (.lit 0) 0 := by simpa using lit (z:=z) (N:=N) 0
theorem one : Ok z N (.lit 1) 1 := by simpa using lit (z:=z) (N:=N) 1

theorem power (hz : IsPrimitiveRoot z 42) (j : ℕ) : Ok z N (.power N j) (z^j) := by
  refine ⟨one_ne_zero,?_⟩
  simpa only [Rad.power,Nat.cast_one,one_mul,Int.cast_natCast,ZMod.natCast_mod,Nat.cast_pow,
    pow_mod_eq hz.pow_eq_one] using Shadow.atom (z:=z) (N:=N) (j%42)

theorem neg (h : Ok z N a x) : Ok z N a.neg (-x) := by
  exact ⟨h.1,by simpa only [Rad.neg,mul_neg,Int.cast_neg] using h.2.neg⟩

theorem grow (h : Ok z N a x) (hk : a.den ∣ k) :
    Shadow z N ((k:ℂ)*x) ((((k/a.den:ℕ):ℤ)*a.num:ℤ):Res N) ((k/a.den)*a.size) := by
  have hh := (Shadow.int (z:=z) (N:=N) (k/a.den:ℕ)).mul h.2
  simpa only [Int.natAbs_natCast,Int.cast_mul,Int.cast_natCast,← mul_assoc,← Nat.cast_mul,
    Nat.div_mul_cancel hk] using hh

theorem plus (h : Ok z N a x) (g : Ok z N b y) : Ok z N (a.plus b) (x+y) := by
  refine ⟨Nat.lcm_ne_zero h.1 g.1,?_⟩
  simpa only [Rad.plus,mul_add,Int.cast_add] using
    (h.grow (Nat.dvd_lcm_left _ _)).add (g.grow (Nat.dvd_lcm_right _ _))

theorem times (h : Ok z N a x) (g : Ok z N b y) : Ok z N (.times N a b) (x*y) := by
  refine ⟨mul_ne_zero h.1 g.1,?_⟩
  simp only [Rad.times,Nat.cast_mul,ZMod.intCast_mod,Int.cast_mul]
  rw [mul_mul_mul_comm]
  exact h.2.mul g.2

theorem divide (h : Ok z N a x) (hk : k≠0) : Ok z N (a.divide k) (x/k) := by
  refine ⟨mul_ne_zero h.1 hk,?_⟩
  simp only [Rad.divide,Nat.cast_mul,mul_assoc,mul_div_cancel₀ _ (show (k:ℂ) ≠ 0 from Nat.cast_ne_zero.mpr hk)]
  exact h.2

theorem vanish (h : Ok z N a x) (hz : IsPrimitiveRoot z 42) (hn : 2 ≤ N)
    (ht : a.test N) : x=0 := by
  simp only [Rad.test,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at ht
  have he : (a.num : Res N) = 0 := by
    rw [← ZMod.intCast_mod a.num (modulus N),ht.2,Int.cast_zero]
  have hh := h.2
  rw [he] at hh
  exact (mul_eq_zero.mp (hh.detect hz hn ht.1)).resolve_left (Nat.cast_ne_zero.mpr h.1)

end Ok
end Rad
end Hepta.High

