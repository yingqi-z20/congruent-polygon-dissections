module
public import Hepta.FrameLattice

@[expose] public section
noncomputable section
namespace Hepta.Frame
open Finset Function

variable {m : ℕ} (P : Frame m) {R : Type*} [AddCommGroup R] {a b : Cycle m}

def Fixed (f : P.lattice →+ R) (a : Cycle m) : Prop := ∀ x, f (P.spin a x) = f x

variable {P} {f : P.lattice →+ R}

theorem Fixed.inv (h : P.Fixed f a) : P.Fixed f a⁻¹ := by
  intro x
  exact (h _).symm.trans (by rw [P.spin_spin,mul_inv_cancel,P.spin_one])

theorem Fixed.pow (h : P.Fixed f a) (n : ℕ) : P.Fixed f (a^n) := by
  induction n with
  | zero => intro x; simp
  | succ n ih =>
    intro x
    rw [pow_succ',← P.spin_spin,h _,ih _]

theorem Fixed.spin (h : P.Fixed f a) (b : Cycle m) : P.Fixed (f.comp (P.spin b)) a := by
  intro x
  rw [AddMonoidHom.comp_apply,P.spin_spin,mul_comm,← P.spin_spin,h _]
  rfl

theorem Fixed.mirror (h : P.Fixed f a) : P.Fixed (f.comp P.refl) a := by
  intro x
  rw [AddMonoidHom.comp_apply,P.refl_spin,h.inv _]
  rfl

theorem Fixed.symm (h : P.Fixed f a) :
    P.Fixed (f + f.comp P.refl) a ∧ ∀ x, (f + f.comp P.refl) (P.refl x) = (f + f.comp P.refl) x := by
  constructor
  · intro x
    rw [AddMonoidHom.add_apply,h _,h.mirror _]
    rfl
  · intro x
    simp only [AddMonoidHom.add_apply,AddMonoidHom.comp_apply,P.refl_refl,add_comm]

theorem anti_of_zero (h : f + f.comp P.refl = 0) (x) : f (P.refl x) = - f x :=
  eq_neg_of_add_eq_zero_right (DFunLike.congr_fun h x)

theorem fixed_square (h : f + f.comp P.refl = 0)
    (h' : f.comp (P.spin b) + (f.comp (P.spin b)).comp P.refl = 0) :
    P.Fixed f (b^2) := by
  intro x
  have h₀ := anti_of_zero h' (P.spin b x)
  simp only [AddMonoidHom.comp_apply,P.refl_spin,P.spin_spin,mul_inv_cancel,P.spin_one,
    anti_of_zero h] at h₀
  rw [sq]
  exact neg_injective h₀.symm

variable {p q n : ℕ} [Fact p.Prime]

theorem Fixed.zero {g : P.lattice →+ ZMod p} (hg : P.Fixed g b)
    (hb : IsPrimitiveRoot (b.val:ℂ) q) (hq : 1 < q) (hp : (q : ZMod p) ≠ 0) : g = 0 := by
  apply AddMonoidHom.ext
  intro x
  have hs : ∑ i ∈ range q, P.spin (b^i) x = 0 := by
    apply Subtype.ext
    change P.lattice.subtype (∑ i ∈ range q, P.spin (b^i) x) = 0
    rw [map_sum]
    simp only [AddSubgroup.subtype_apply,P.spin_val,Subgroup.coe_pow,Circle.coe_pow,
      ← sum_mul,hb.geom_sum_eq_zero hq,zero_mul]
  have he := congrArg g hs
  simp only [map_sum,map_zero,hg.pow _ _,sum_const,card_range,nsmul_eq_mul] at he
  exact (mul_eq_zero.mp he).resolve_left hp

variable (P)

/-- Symmetrization is nonzero for some choice of phase.  A second turn
with square of nontrivial order prime to the residue characteristic
rules out the possibility that every phase is antisymmetric. -/
theorem symmetric [NeZero m] (h : ∃ i, P.t i ≠ 0)
    (ha : a^(p^n) = 1) (hb : IsPrimitiveRoot (((b^2).val):ℂ) q) (hq : 1 < q)
    (hp : (q : ZMod p) ≠ 0) :
    ∃ g : P.lattice →+ ZMod p, g ≠ 0 ∧ P.Fixed g a ∧ ∀ x, g (P.refl x) = g x := by
  have := P.nontrivial_lattice h
  obtain ⟨g,hg,he⟩ := Lat.invariant (p := p) (n := n) P.lattice_fg (P.spin a)
    (fun x => by rw [P.spin_pow,ha,P.spin_one])
  have hi : P.Fixed g a := he
  by_cases hs : g + g.comp P.refl = 0
  · let u := g.comp (P.spin b)
    refine ⟨u + u.comp P.refl,fun hu => hg ?_,(hi.spin b).symm⟩
    exact (fixed_square hs hu).zero hb hq hp
  · exact ⟨_,hs,hi.symm⟩

end Hepta.Frame

