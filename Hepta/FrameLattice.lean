module
public import Hepta.FixedFunctional
public import Hepta.RankTheorem

@[expose] public section
noncomputable section
namespace Hepta
open Complex Function Finset
open scoped ComplexConjugate

/-- Reflection in the axis with phase w. -/
def mirrorAt (w : Circle) : ℂ →+ ℂ where
  toFun z := w * conj z
  map_zero' := by simp
  map_add' _ _ := by simp [mul_add]

theorem mirrorAt_apply (w : Circle) (z : ℂ) : mirrorAt w z = w * conj z := rfl

@[simp] theorem mirrorAt_twice (w : Circle) (z : ℂ) :
    mirrorAt w (mirrorAt w z) = z := by
  rw [mirrorAt_apply,mirrorAt_apply,map_mul,starRingEnd_self_apply,
    ← inv_eq_conj (Circle.norm_coe w),← mul_assoc,mul_inv_cancel₀ (Circle.coe_ne_zero _),one_mul]

theorem mirrorAt_mul (w a : Circle) (z : ℂ) :
    mirrorAt w (a*z) = ((a⁻¹:Circle):ℂ) * mirrorAt w z := by
  rw [mirrorAt_apply,mirrorAt_apply,map_mul,Circle.coe_inv,inv_eq_conj (Circle.norm_coe a)]
  ac_rfl

def tilt (w : Circle) (b : Bool) : ℂ →+ ℂ := if b then mirrorAt w else AddMonoidHom.id _

variable {m : ℕ}

/-- A finite system of five motions in relative coordinates. -/
structure Frame (m : ℕ) where
  axis : Circle
  rev : Fin 5 → Bool
  dir : Fin 5 → Cycle m
  t : Fin 5 → ℂ

namespace Frame
variable (P : Frame m)

def val (v : Deck m) (i : Fin 5) : ℂ :=
  (v.2.val:ℂ) * tilt P.axis v.1 (P.t i)

def linear (i : Fin 5) (x : ℂ) : ℂ :=
  ((P.dir i).val:ℂ) * tilt P.axis (P.rev i) x

def move (i : Fin 5) (v : Deck m) : Deck m :=
  (v.1 ^^ P.rev i,v.2 * if v.1 then (P.dir i)⁻¹ else P.dir i)

def orbit : Set ℂ := Set.range (fun z : Deck m × Fin 5 => P.val z.1 z.2)

def lattice : AddSubgroup ℂ := AddSubgroup.closure P.orbit

theorem lattice_fg [NeZero m] : P.lattice.FG :=
  (AddSubgroup.fg_iff _).mpr ⟨_,rfl,Set.finite_range _⟩

theorem in_lattice (v i) : P.val v i ∈ P.lattice :=
  AddSubgroup.subset_closure (Set.mem_range_self (f := fun z : Deck m × Fin 5 => P.val z.1 z.2) (v,i))

def entry (v : Deck m) (i : Fin 5) : P.lattice := ⟨_,P.in_lattice v i⟩

theorem spin_mem (a : Cycle m) (x : P.lattice) : (a.val:ℂ) * x.val ∈ P.lattice := by
  refine AddSubgroup.closure_induction (p := fun x _ => (a.val:ℂ)*x ∈ P.lattice)
    ?_ (by simp) ?_ ?_ x.property
  · rintro _ ⟨⟨⟨b,y⟩,i⟩,rfl⟩
    simpa only [val,Subgroup.coe_mul,Circle.coe_mul,mul_assoc] using P.in_lattice (b,a*y) i
  · intro u v _ _ hu hv
    rw [mul_add]
    exact P.lattice.add_mem hu hv
  · intro u _ hu
    rw [mul_neg]
    exact P.lattice.neg_mem hu

theorem reflect_mem (x : P.lattice) : mirrorAt P.axis x.val ∈ P.lattice := by
  refine AddSubgroup.closure_induction (p := fun x _ => mirrorAt P.axis x ∈ P.lattice)
    ?_ (by simp) ?_ ?_ x.property
  · rintro _ ⟨⟨⟨b,y⟩,i⟩,rfl⟩
    have h := P.in_lattice (!b,y⁻¹) i
    cases b <;> simp [val,tilt,mirrorAt_mul] at h ⊢ <;> exact h
  · intro u v _ _ hu hv
    rw [map_add]
    exact P.lattice.add_mem hu hv
  · intro u _ hu
    rw [map_neg]
    exact P.lattice.neg_mem hu

def spin (a : Cycle m) : P.lattice →+ P.lattice where
  toFun x := ⟨_,P.spin_mem a x⟩
  map_zero' := Subtype.ext (mul_zero _)
  map_add' _ _ := Subtype.ext (mul_add ..)

def refl : P.lattice →+ P.lattice where
  toFun x := ⟨_,P.reflect_mem x⟩
  map_zero' := Subtype.ext (map_zero _)
  map_add' _ _ := Subtype.ext (map_add _ _ _)

theorem spin_val (a : Cycle m) (x) : (P.spin a x).val = (a.val:ℂ) * x.val := rfl
theorem refl_val (x) : (P.refl x).val = mirrorAt P.axis x.val := rfl

theorem refl_refl (x) : P.refl (P.refl x) = x := Subtype.ext (mirrorAt_twice _ _)

theorem spin_spin (a b : Cycle m) (x) : P.spin a (P.spin b x) = P.spin (a*b) x :=
  Subtype.ext (by rw [spin_val,spin_val,spin_val,Subgroup.coe_mul,Circle.coe_mul,mul_assoc])

theorem refl_spin (a : Cycle m) (x) : P.refl (P.spin a x) = P.spin a⁻¹ (P.refl x) :=
  Subtype.ext (mirrorAt_mul _ _ _)

@[simp] theorem spin_one (x) : P.spin 1 x = x :=
  Subtype.ext (by rw [spin_val,Subgroup.coe_one,Circle.coe_one,one_mul])

theorem spin_pow (a : Cycle m) (x) (n : ℕ) : (P.spin a)^[n] x = P.spin (a^n) x := by
  induction n with
  | zero => simp
  | succ n ih => rw [iterate_succ_apply',ih,P.spin_spin,pow_succ']

def shift (i : Fin 5) : P.lattice := P.entry (false,1) i

@[simp] theorem shift_val (i) : (P.shift i).val = P.t i := by
  change P.val (false,1) i = _
  simp [val,tilt]

theorem entry_def (v : Deck m) (i) : P.entry v i =
    P.spin v.2 (if v.1 then P.refl (P.shift i) else P.shift i) := by
  apply Subtype.ext
  change P.val v i = _
  obtain ⟨b,y⟩ := v
  cases b <;> simp [val,spin_val,refl_val,tilt]

theorem nontrivial_lattice (h : ∃ i, P.t i ≠ 0) : Nontrivial P.lattice := by
  obtain ⟨i,hi⟩ := h
  exact ⟨P.shift i,0,fun he => hi ((P.shift_val i).symm.trans (congrArg Subtype.val he))⟩

theorem detects {R : Type*} [AddCommGroup R] {f : P.lattice →+ R}
    (hf : f ≠ 0) : ∃ v i, f (P.entry v i) ≠ 0 := by
  by_contra! hn
  apply hf
  apply AddMonoidHom.ext
  intro x
  change f x = 0
  refine AddSubgroup.closure_induction (p := fun x hx => f ⟨x,hx⟩ = 0)
    ?_ (map_zero _) ?_ ?_ x.property
  · rintro _ ⟨⟨v,i⟩,rfl⟩
    exact hn v i
  · intro u v hu hv eu ev
    exact (map_add f (⟨u,hu⟩ : P.lattice) (⟨v,hv⟩ : P.lattice)).trans (by rw [eu,ev,add_zero])
  · intro u hu eu
    exact (map_neg f (⟨u,hu⟩ : P.lattice)).trans (by rw [eu,neg_zero])

end Frame
end Hepta

