module
public import Hepta.CurveCert

@[expose] public section
namespace Hepta.Pack
open Complex
open scoped ComplexConjugate


open High

/-- Common syntax for simultaneous evaluation at the physical point, the
characteristic-zero comparison algebra and the finite place. -/
inductive Term where
  | zero
  | one
  | var (i : Fin 6)
  | root (j : ℕ)
  | num (c : NumK)
  | add (a b : Term)
  | mul (a b : Term)
  | neg (a : Term)

namespace Term

instance : Zero Term := ⟨.zero⟩
instance : One Term := ⟨.one⟩

def plus : Term → Term → Term
  | .zero,b => b
  | a,.zero => a
  | a,b => .add a b

def times : Term → Term → Term
  | .zero,_ | _,.zero => .zero
  | .one,b => b
  | a,.one => a
  | a,b => .mul a b

def minus : Term → Term
  | .zero => .zero
  | a => .neg a

instance : Add Term := ⟨plus⟩
instance : Mul Term := ⟨times⟩
instance : Neg Term := ⟨minus⟩
instance : Sub Term := ⟨fun a b => a+ -b⟩

def exp (a : Term) : ℕ → Term
  | 0 => 1
  | n+1 => exp a n * a

noncomputable def ev (z : ℂ) (x : Fin 6 → ℂ) : Term → ℂ
  | .zero => 0
  | .one => 1
  | .var i => x i
  | .root j => z^j
  | .num c => c.val z
  | .add a b => ev z x a + ev z x b
  | .mul a b => ev z x a * ev z x b
  | .neg a => -ev z x a

section
variable (z : ℂ) (x : Fin 6 → ℂ)

@[simp] theorem ev_zero : ev z x 0 = 0 := rfl
@[simp] theorem ev_one : ev z x 1 = 1 := rfl
@[simp] theorem ev_var (i) : ev z x (.var i) = x i := rfl
@[simp] theorem ev_root (i) : ev z x (.root i) = z^i := rfl
@[simp] theorem ev_num (c) : ev z x (.num c) = c.val z := rfl

@[simp] theorem ev_add (a b) : ev z x (a+b) = ev z x a+ev z x b := by
  change ev z x (plus a b) = _
  unfold plus
  split <;> simp [ev]
@[simp] theorem ev_mul (a b) : ev z x (a*b) = ev z x a*ev z x b := by
  change ev z x (times a b) = _
  unfold times
  split <;> simp [ev]
@[simp] theorem ev_neg (a) : ev z x (-a) = -ev z x a := by
  change ev z x (minus a) = _
  unfold minus
  split <;> simp [ev]
@[simp] theorem ev_sub (a b) : ev z x (a-b) = ev z x a-ev z x b := by
  change ev z x (a+ -b) = _
  rw [ev_add,ev_neg,sub_eq_add_neg]
@[simp] theorem ev_exp (a j) : ev z x (a.exp j) = ev z x a ^ j := by
  induction j <;> simp_all [exp,pow_succ]
end

def safe : Term → Bool
  | .num c => c.legal
  | .neg a => a.safe
  | .add a b | .mul a b => a.safe && b.safe
  | _ => true

def bottom : Term → Sparse
  | .zero => []
  | .one => [(1,1)]
  | .var i => [(variableKey i,1)]
  | .root j => [(1,3^(j%42)%43)]
  | .num c => [(1,c.bot)]
  | .add a b => Sparse.plus a.bottom b.bottom
  | .mul a b => Sparse.times a.bottom b.bottom
  | .neg a => Sparse.scale 1 42 a.bottom

def top (c : Curve) : Term → High.Seq
  | .zero => []
  | .one => [.lit 1]
  | .var i => c.sub i
  | .root j => [.power c.N j]
  | .num b => [b.hi c.N]
  | .add a b => High.Seq.plus (top c a) (top c b)
  | .mul a b => High.Seq.times c.N c.reduction (top c a) (top c b)
  | .neg a => High.Seq.neg (top c a)

def test (c : Curve) (u : Term) := u.safe && High.Seq.test c.N (u.top c)

variable {A : Type*} [CommRing A] [Algebra ℂ A] {z : ℂ} {c : Curve}
  {X : A} {y : Fin 6 → A}

theorem compile (hz : IsPrimitiveRoot z 42) (hc : Curve.Realization c z X y)
    (x : Fin 6 → ℂ) (u : Term) (hu : u.safe) :
    ∃ b : A, Pairing z x y u.bottom (u.ev z x) b ∧ High.Seq.Ok z c.N X (u.top c) b := by
  induction u with
  | zero => exact ⟨_,.nil,.nil⟩
  | one =>
    refine ⟨algebraMap ℂ A 1,Pairing.scalar (by simpa [ev] using Red.natural z 1),?_⟩
    exact .scalar .one
  | var i => exact ⟨_,Pairing.variableAt i,hc.coords i⟩
  | root j =>
    have h : Red z (z^j) ((3^(j%42)%43:ℕ):F) := by
      rw [ZMod.natCast_mod,Nat.cast_pow,Nat.cast_ofNat,pow_mod_eq prim43.pow_eq_one]
      exact (Red.gen z).pow j
    exact ⟨_,Pairing.scalar h,.scalar (Rad.Ok.power hz _)⟩
  | num k => exact ⟨_,Pairing.scalar (NumK.low_ok hz k hu),.scalar (NumK.hi_ok hz _ _)⟩
  | add a b ia ib =>
    obtain ⟨u,ha,ha'⟩ := ia ((Bool.and_eq_true _ _ |>.mp hu).1)
    obtain ⟨v,hb,hb'⟩ := ib ((Bool.and_eq_true _ _ |>.mp hu).2)
    exact ⟨_,ha.plus hb,ha'.plus hb'⟩
  | mul a b ia ib =>
    obtain ⟨u,ha,ha'⟩ := ia ((Bool.and_eq_true _ _ |>.mp hu).1)
    obtain ⟨v,hb,hb'⟩ := ib ((Bool.and_eq_true _ _ |>.mp hu).2)
    exact ⟨_,ha.times hb,High.Seq.Ok.times hc.rule ha' hb'⟩
  | neg a ih =>
    obtain ⟨u,h,h'⟩ := ih hu
    refine ⟨_,?_,h'.neg⟩
    have ht : Red z (-1) ((42:ℕ):F) := by
      rw [show ((42:ℕ):F) = -1 by decide]
      exact (Red.one z).neg
    simpa [bottom,ev] using Pairing.scale one_ne_zero ht h

theorem checked (hz : IsPrimitiveRoot z 42) (hc : Curve.Realization c z X y)
    (x : Fin 6 → ℂ) {u : Term} (hu : u.test c) :
    Pairing z x y u.bottom (u.ev z x) 0 := by
  rw [test,Bool.and_eq_true] at hu
  obtain ⟨b,h,hb⟩ := compile hz hc x u hu.1
  rwa [hb.vanish hz hc.big hu.2] at h

end Term
end Hepta.Pack

