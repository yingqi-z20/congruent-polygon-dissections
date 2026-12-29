module
public import Hepta.ExactSparse

@[expose] public section
namespace Hepta.Pack
open Complex
open scoped ComplexConjugate


open High
namespace Term
def substitute (N : ℕ) (p : Fin 6 → Exact) : Term → Exact
  | .zero => []
  | .one => [(1,.lit 1)]
  | .var i => p i
  | .root j => [(1,.power N j)]
  | .num b => [(1,b.hi N)]
  | .add a b => Exact.plus (substitute N p a) (substitute N p b)
  | .mul a b => Exact.times N (substitute N p a) (substitute N p b)
  | .neg a => Exact.scale N 1 (.lit (-1)) (substitute N p a)

def subsTest (N : ℕ) (p : Fin 6 → Exact) (u : Term) : Bool :=
  u.safe && (u.substitute N p).all (fun m => m.1%49 == 0 || m.2.test N)

variable {A : Type*} [CommRing A] [Algebra ℂ A] {z : ℂ} {N : ℕ}
  {p : Fin 6 → Exact} {s y : Fin 6 → A}

theorem expand (hz : IsPrimitiveRoot z 42) (hc : ∀ i, Represents z N s (p i) (y i))
    (x : Fin 6 → ℂ) (u : Term) (hu : u.safe) :
    ∃ b : A, Pairing z x y u.bottom (u.ev z x) b ∧ Represents z N s (u.substitute N p) b := by
  induction u with
  | zero => exact ⟨_,.nil,.nil⟩
  | one =>
    refine ⟨algebraMap ℂ A 1,Pairing.scalar (by simpa [ev] using Red.natural z 1),?_⟩
    exact .scalar .one
  | var i => exact ⟨_,Pairing.variableAt i,hc i⟩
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
    exact ⟨_,ha.times hb,ha'.times hb'⟩
  | neg a ih =>
    obtain ⟨u,h,h'⟩ := ih hu
    refine ⟨_,?_,h'.neg⟩
    have ht : Red z (-1) ((42:ℕ):F) := by
      rw [show ((42:ℕ):F) = -1 by decide]
      exact (Red.one z).neg
    simpa [bottom,ev] using Pairing.scale one_ne_zero ht h

theorem subs_checked (hz : IsPrimitiveRoot z 42) (hc : ∀ i, Represents z N s (p i) (y i))
    (hn : 2 ≤ N) (he : s 3 ^ 2 = 0) (x : Fin 6 → ℂ) {u : Term} (hu : u.subsTest N p) :
    Pairing z x y u.bottom (u.ev z x) 0 := by
  rw [subsTest,Bool.and_eq_true] at hu
  obtain ⟨b,h,hb⟩ := expand hz hc x u hu.1
  rwa [hb.vanish hz hn he hu.2] at h

end Term
end Hepta.Pack
