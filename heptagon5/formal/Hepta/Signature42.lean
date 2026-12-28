module
public import Hepta.Letter

/-! The concrete root in characteristic 2689 is a one-sided filter. Only
non-vanishing is inferred from tests over the finite field. -/

@[expose] public section
namespace Hepta.Q42

def number (x k : ℕ) : ℕ := 10 ^ (x*k%42) % 2689
def Word.neg (w : Word) : Word := ⟨42-w.a,42-w.b,42-w.c⟩

def Word.tot (w : Word) (f : Bool) (k : ℕ) :=
  1 + number w.a k + number w.b k + (if f then number w.c k else 0)

def Word.rest (w : Word) (f : Bool) (k : ℕ) :=
  1 + (if f then 0 else number w.c k)

def Word.detect (w : Word) (f : Bool) (k : ℕ) : Bool :=
  (w.tot f k * w.neg.tot f k)%2689 == (w.rest f k * w.neg.rest f k)%2689

def Word.ready (w : Word) (f : Bool) : Bool :=
  (w.detect f 1 || w.detect f 2) &&
  !(w.a%3 == 0 && w.b%3 == 0 && w.c%3 == 0) &&
  !(w.a%7 == 0 && w.b%7 == 0 && w.c%7 == 0)

noncomputable section
open Gr Num Finset
open Polynomial

set_option maxRecDepth 8192 in
local instance : Fact (Nat.Prime 2689) := ⟨by decide +kernel⟩

theorem tens : IsPrimitiveRoot (10 : ZMod 2689) 42 := by
  apply (IsPrimitiveRoot.iff (by decide : 0 < 42)).mpr
  have ht : ∀ i : Fin 42, 0 < i.val → (10 : ZMod 2689)^i.val ≠ 1 := by decide +kernel
  exact ⟨by decide +kernel,fun l hl hk => ht ⟨l,hk⟩ hl⟩

theorem number_cast (x k) : (number x k : ZMod 2689) = ((10:ZMod 2689)^x)^k := by
  unfold number
  rw [← ZMod.val_natCast,ZMod.natCast_zmod_val,Nat.cast_pow,Nat.cast_ofNat,
    pow_mod_eq tens.pow_eq_one,pow_mul]

def Word.total (w : Word) (f : Bool) (k : ℕ) : ℤ[X] :=
  1+(Polynomial.X^w.a)^k+(Polynomial.X^w.b)^k+(if f then (Polynomial.X^w.c)^k else 0)

def Word.other (w : Word) (f : Bool) (k : ℕ) : ℤ[X] :=
  1+(if f then 0 else (Polynomial.X^w.c)^k)

theorem Word.cast_tot (w : Word) (f k) : (w.tot f k : ZMod 2689) =
    aeval (10 : ZMod 2689) (w.total f k) := by
  cases f <;> simp [tot,total,number_cast]

theorem Word.cast_rest (w : Word) (f k) : (w.rest f k : ZMod 2689) =
    aeval (10 : ZMod 2689) (w.other f k) := by
  cases f <;> simp [rest,other,number_cast]

variable {g : Fin 5 → Placement} {b f : Bool} {L : Layout 7}
    {n : Names g b f} {D : Diagram g 42} {z : ℂ} {w : Word}

theorem inv_eq {i : ℕ} (hz : IsPrimitiveRoot z 42) (hi : i < 42) (k : ℕ) :
    ((z^i)^k)⁻¹ = (z^(42-i))^k := by
  rw [← inv_pow]
  congr 1
  apply inv_eq_of_mul_eq_one_right
  rw [← pow_add,Nat.add_sub_of_le hi.le,hz.pow_eq_one]

theorem Spelling.detect (s : Spelling n D z w) {k : ℕ} (h : D.Sing k) :
    w.detect f k = true := by
  rw [Word.detect,beq_iff_eq]
  apply (ZMod.natCast_eq_natCast_iff _ _ 2689).mp
  rw [Nat.cast_mul,Nat.cast_mul,Word.cast_tot,Word.cast_tot,Word.cast_rest,Word.cast_rest,
    ← map_mul,← map_mul]
  apply lift_cyclo s.prim tens (by decide)
  have hh := (D.sing_at (b:=b)).mp h
  rw [sqSum,sqSum,n.side_sum,n.side_sum,n.back_sum,n.back_sum] at hh
  have ha : w.atSlot 1 = w.a := rfl
  have hb : w.atSlot 2 = w.b := rfl
  have hc : w.atSlot 4 = w.c := rfl
  have h₀ : w.atSlot 0 = 0 := rfl
  have h₃ : w.atSlot 3 = 0 := rfl
  obtain ⟨h₁,h₂,h₄⟩ := s.small
  simpa only [raise,s.val,h₀,h₃,ha,hb,hc,pow_zero,one_pow,inv_one,inv_eq s.prim h₁,
    inv_eq s.prim h₂,inv_eq s.prim h₄,Word.total,Word.other,Word.neg,
    map_mul,map_add,map_one,map_pow,map_zero,aeval_X,apply_ite (aeval z)] using hh

theorem Spelling.ready (s : Spelling n D z w) (hg : L.realizes g)
    (he : ∀ i z, (g i).atPt z = L.f i z) : w.ready f = true := by
  have h := (D.first_or_second hg).imp s.detect s.detect
  have hf := s.full he
  simpa only [Word.ready,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',
    ← Bool.not_eq_true,beq_iff_eq,and_assoc,← Nat.dvd_iff_mod_eq_zero] using And.intro (And.intro h hf.1) hf.2

end
end Hepta.Q42
