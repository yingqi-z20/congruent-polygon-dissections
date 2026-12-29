module
public import Hepta.TwinNames
public import Hepta.CheckedTwin

@[expose] public section
namespace Hepta.RotBound
noncomputable section
open Gr Num Finset
open Polynomial

local instance : Fact (Nat.Prime 10333) := by
  have ht : ∀ i : Fin 102, 2 ≤ i.val → ¬i.val ∣ 10333 := by decide +kernel
  refine ⟨Nat.prime_def_le_sqrt.mpr ⟨by decide,fun i hi hs => ht ⟨i,?_⟩ hi⟩⟩
  exact lt_of_le_of_lt hs (Nat.sqrt_lt.mpr (by decide))

theorem fourteens : IsPrimitiveRoot (14 : ZMod 10333) 84 := by
  apply (IsPrimitiveRoot.iff (by decide : 0 < 84)).mpr
  have ht : ∀ i : Fin 84, 0 < i.val → 14^i.val%10333 ≠ 1 := by decide +kernel
  have h (i : ℕ) : (14:ZMod 10333)^i = 1 ↔ 14^i%10333 = 1 := by
    have he := ZMod.natCast_eq_natCast_iff (14^i) 1 10333
    rw [Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one] at he
    exact he
  exact ⟨(h _).mpr (by decide +kernel),fun l hl hk e => ht ⟨l,hk⟩ hl ((h _).mp e)⟩

theorem power_cast (x k) : (power x k : ZMod 10333) = ((14:ZMod 10333)^x)^k := by
  unfold power
  rw [← ZMod.val_natCast,ZMod.natCast_zmod_val,Nat.cast_pow,Nat.cast_ofNat,
    pow_mod_eq fourteens.pow_eq_one,pow_mul]

def Code.total (w : Code) (f : Bool) (k : ℕ) : ℤ[X] :=
  1+(Polynomial.X^w.a)^k+(Polynomial.X^w.b)^k+(if f then (Polynomial.X^w.c)^k else 0)

def Code.other (w : Code) (f : Bool) (k : ℕ) : ℤ[X] :=
  1+(if f then 0 else (Polynomial.X^w.c)^k)

theorem Code.cast_top (w : Code) (f k) : (w.top f k : ZMod 10333) =
    aeval (14 : ZMod 10333) (w.total f k) := by
  cases f <;> simp [top,total,power_cast]

theorem Code.cast_bot (w : Code) (f k) : (w.bot f k : ZMod 10333) =
    aeval (14 : ZMod 10333) (w.other f k) := by
  cases f <;> simp [bot,other,power_cast]

def Code.atSlot (w : Code) (i : Fin 5) : ℕ := ![0,w.a,w.b,0,w.c] i

structure Scale {g : Fin 5 → Placement} {b f : Bool} {m : ℕ}
    (n : Names g b f) (D : Diagram g m) (z : ℂ) (q : ℕ) (w : Code) : Prop where
  prim : IsPrimitiveRoot z 84
  small : w.a < 84 ∧ w.b < 84 ∧ w.c < 84
  val : ∀ i, D.values (n.e i) ^ q = z^(w.atSlot i)

variable {m q : ℕ} {g : Fin 5 → Placement} {b f : Bool} {L : Layout 7}
    {n : Names g b f} {D : Diagram g m} {z : ℂ} {w : Code}

theorem inv_eq {i : ℕ} (hz : IsPrimitiveRoot z 84) (hi : i < 84) (k : ℕ) :
    ((z^i)^k)⁻¹ = (z^(84-i))^k := by
  rw [← inv_pow]
  congr 1
  apply inv_eq_of_mul_eq_one_right
  rw [← pow_add,Nat.add_sub_of_le hi.le,hz.pow_eq_one]

theorem Scale.detect (s : Scale n D z q w) {k : ℕ} (h : D.Sing (q*k)) :
    w.atK f k = true := by
  rw [Code.atK,beq_iff_eq]
  apply (ZMod.natCast_eq_natCast_iff _ _ 10333).mp
  rw [Nat.cast_mul,Nat.cast_mul,Code.cast_top,Code.cast_top,Code.cast_bot,Code.cast_bot,
    ← map_mul,← map_mul]
  apply lift_cyclo s.prim fourteens (by decide)
  have hh := (D.sing_at (b:=b)).mp h
  rw [sqSum,sqSum,n.side_sum,n.side_sum,n.back_sum,n.back_sum] at hh
  have ha : w.atSlot 1 = w.a := rfl
  have hb : w.atSlot 2 = w.b := rfl
  have hc : w.atSlot 4 = w.c := rfl
  have h₀ : w.atSlot 0 = 0 := rfl
  have h₃ : w.atSlot 3 = 0 := rfl
  obtain ⟨h₁,h₂,h₄⟩ := s.small
  simp only [raise,pow_mul] at hh
  simpa only [s.val,h₀,h₃,ha,hb,hc,pow_zero,one_pow,inv_one,inv_eq s.prim h₁,
    inv_eq s.prim h₂,inv_eq s.prim h₄,Code.total,Code.other,Code.neg,
    map_mul,map_add,map_one,map_pow,map_zero,aeval_X,apply_ite (aeval z)] using hh

end
end Hepta.RotBound
