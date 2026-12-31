module

public import Mathlib.RingTheory.Finiteness.Nakayama
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.Algebra.Module.ZMod

@[expose] public section

/-! A residue map for arbitrary complex translations (section 5).
Reduce the Z[η]-module modulo the kernel of η ↦ ρ. Nakayama's
lemma makes the quotient nonzero, even for transcendental inputs. -/

noncomputable section
namespace Poly.DirectSix
open Polynomial Set
variable {p m k : ℕ} {η : ℂ} {ρ : ZMod p}

/-- The coefficient ring ℤ[η] as a concrete subring of ℂ. -/
abbrev coeff (η : ℂ) : Subalgebra ℤ ℂ := (aeval (R:=ℤ) η).range

def gen (η : ℂ) : coeff η := (aeval (R:=ℤ) η).rangeRestrict X

@[simp] theorem gen_coe (η : ℂ) : (gen η : ℂ) = η := aeval_X _

theorem reduce_gen [Fact p.Prime] [NeZero (m : ZMod p)] (hm : 0 < m)
    (hη : IsPrimitiveRoot η m) (hρ : IsPrimitiveRoot ρ m) :
    ∃ e : coeff η →+* ZMod p, e (gen η) = ρ := by
  let f := (aeval (R:=ℤ) η).rangeRestrict
  let g := aeval (R:=ℤ) ρ
  have hk : RingHom.ker f.toRingHom ≤ RingHom.ker g.toRingHom := by
    intro P hP
    have hz : aeval η P = 0 := congrArg (fun x : coeff η => (x:ℂ)) (RingHom.mem_ker.mp hP)
    have hd := minpoly.isIntegrallyClosed_dvd (hη.isIntegral hm) hz
    rw [← cyclotomic_eq_minpoly hη hm] at hd
    obtain ⟨Q,rfl⟩ := hd
    have h : aeval ρ (cyclotomic m ℤ) = 0 := by
      rw [aeval_def,← eval_map]
      change eval ρ (map (Int.castRingHom (ZMod p)) (cyclotomic m ℤ)) = 0
      rw [map_cyclotomic_int]
      exact isRoot_cyclotomic_iff.mpr hρ
    rw [RingHom.mem_ker,map_mul]
    exact mul_eq_zero_of_left h _
  let hsur : Function.Surjective f := AlgHom.rangeRestrict_surjective _
  refine ⟨(f.liftOfSurjective hsur g hk).toRingHom,?_⟩
  change (f.liftOfSurjective hsur g hk) (f X) = ρ
  rw [AlgHom.liftOfSurjective_apply]
  exact aeval_X _

abbrev lattice (η : ℂ) (τ : Fin k → ℂ) : Submodule (coeff η) ℂ :=
  Submodule.span (coeff η) (Set.range τ)

def entry (η : ℂ) (τ : Fin k → ℂ) (i : Fin k) : lattice η τ :=
  ⟨τ i, Submodule.subset_span (mem_range_self i)⟩

private theorem proper (τ : Fin k → ℂ) (hn : ∃ i, τ i ≠ 0) (e : coeff η →+* ZMod p)
    [Fact p.Prime] :
    ∃ i, entry η τ i ∉ RingHom.ker e • (⊤ : Submodule (coeff η) (lattice η τ)) := by
  let M := lattice η τ
  let I := RingHom.ker e
  let K := I • (⊤ : Submodule (coeff η) M)
  by_contra! hall
  have hs : M ≤ K.map M.subtype := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact ⟨entry η τ i,hall i,rfl⟩
  have htop : (⊤ : Submodule (coeff η) M) ≤ K := by
    intro x _
    obtain ⟨y,hy,hxy⟩ := hs x.property
    exact (show y = x from Subtype.ext hxy) ▸ hy
  have hfg : M.FG := Submodule.fg_span (finite_range _)
  obtain ⟨r,hr,hr'⟩ := Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul
    I ⊤ ((Submodule.fg_top M).mpr hfg) htop
  obtain ⟨i,hi⟩ := hn
  have hz := congrArg (fun x : M => (x:ℂ)) (hr' (entry η τ i) Submodule.mem_top)
  change (r:ℂ)*τ i = 0 at hz
  have hr₀ : r = 0 := Subtype.ext ((mul_eq_zero.mp hz).resolve_right hi)
  have ht := RingHom.mem_ker.mp hr
  simp [hr₀] at ht

/-- A specialization is defined on the translation module itself. The
equivariance is imposed on all its elements. -/
def Compatible (η : ℂ) (τ : Fin k → ℂ) (ρ : ZMod p) (f : lattice η τ →+ ZMod p) : Prop :=
  ∀ x, f (gen η • x) = ρ * f x

def Normalized (w : Fin k → ZMod p) : Prop :=
  ∃ i, w i = 1 ∧ ∀ j, j < i → w j = 0

private theorem field_dual [Fact p.Prime] {G : Type*} [AddCommGroup G] [Module (ZMod p) G]
    {x : G} (hx : x ≠ 0) : ∃ f : G →+ ZMod p, f x = 1 := by
  obtain ⟨φ,hφ⟩ := Module.Projective.exists_dual_eq_one (ZMod p) hx
  exact ⟨φ.toAddMonoidHom,hφ⟩

private theorem dual [Fact p.Prime] {G : Type*} [AddCommGroup G] (hp : ∀ x : G, p • x = 0)
    {x : G} (hx : x ≠ 0) : ∃ f : G →+ ZMod p, f x = 1 := by
  exact @field_dual p _ G _ (AddCommGroup.zmodModule hp) x hx

theorem residue [Fact p.Prime] [NeZero (m : ZMod p)] (hm : 0 < m)
    (hη : IsPrimitiveRoot η m) (hρ : IsPrimitiveRoot ρ m)
    (τ : Fin k → ℂ) (hn : ∃ i, τ i ≠ 0) :
    ∃ f : lattice η τ →+ ZMod p, Compatible η τ ρ f ∧
      Normalized (fun i => f (entry η τ i)) := by
  classical
  obtain ⟨e,he⟩ := reduce_gen hm hη hρ
  let M := lattice η τ
  let I := RingHom.ker e
  let K := I • (⊤ : Submodule (coeff η) M)
  have heq (a : coeff η) (x : M) :
      K.mkQ (a • x) = (e a).val • K.mkQ x := by
    rw [← map_nsmul,← Nat.cast_smul_eq_nsmul (coeff η),← sub_eq_zero,← map_sub]
    have hs := sub_smul a ((e a).val : coeff η) x
    rw [← hs]
    apply (Submodule.Quotient.mk_eq_zero K).mpr
    apply Submodule.smul_mem_smul _ Submodule.mem_top
    rw [RingHom.mem_ker,map_sub,map_natCast,ZMod.natCast_zmod_val,sub_self]
  have hp (z : M ⧸ K) : p • z = 0 := by
    obtain ⟨x,rfl⟩ := Submodule.Quotient.mk_surjective K z
    change p • K.mkQ x = 0
    rw [← map_nsmul,← Nat.cast_smul_eq_nsmul (coeff η)]
    apply (Submodule.Quotient.mk_eq_zero K).mpr
    apply Submodule.smul_mem_smul _ Submodule.mem_top
    rw [RingHom.mem_ker,map_natCast,ZMod.natCast_self]
  have hs : {i | entry η τ i ∉ K}.Nonempty := proper τ hn e
  obtain ⟨i,hi,hmin⟩ := exists_min_image _ id (Set.toFinite _) hs
  have hx : K.mkQ (entry η τ i) ≠ 0 := mt (Submodule.Quotient.mk_eq_zero K).mp hi
  obtain ⟨ψ,hφ⟩ := dual hp hx
  refine ⟨ψ.comp K.mkQ.toAddMonoidHom,?_,i,hφ,?_⟩
  · intro x
    change ψ (K.mkQ (gen η • x)) = ρ * ψ (K.mkQ x)
    rw [heq,he,map_nsmul,← Nat.cast_smul_eq_nsmul (ZMod p),ZMod.natCast_zmod_val,smul_eq_mul]
  · intro j hj
    have hk : entry η τ j ∈ K := by
      by_contra h
      exact hj.not_ge (hmin j h)
    change ψ (K.mkQ (entry η τ j)) = 0
    rw [show K.mkQ (entry η τ j) = 0 from (Submodule.Quotient.mk_eq_zero K).mpr hk,map_zero]

theorem Compatible.power {τ : Fin k → ℂ} {f : lattice η τ →+ ZMod p}
    (hf : Compatible η τ ρ f) (j : ℕ) (x) : f (gen η ^ j • x) = ρ^j * f x := by
  induction j with
  | zero => simp
  | succ j ih => rw [pow_succ',mul_smul,hf,ih,pow_succ' ρ,mul_assoc]

end Poly.DirectSix
