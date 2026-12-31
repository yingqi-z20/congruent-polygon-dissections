module

public import Poly.DirectSixRank
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.RingTheory.PowerSeries.NoZeroDivisors

@[expose] public section

/-!
# Specialization by formal exponential series in positive characteristic

The translation lattice is free over the integers. Lift an additive field
coordinate to an integer linear map before exponentiating. The resulting
character is multiplicative in the full power series ring, and only its
coefficients below the characteristic need to agree with exp.
-/

noncomputable section
namespace Poly.DirectSix.Series
open PowerSeries

variable {p : ℕ} [hp : Fact (Nat.Prime p)]
local notation "K" => ZMod p
local notation "S" => PowerSeries K

def ExpTo (x : K) (g : S) : Prop :=
  ∀ n, n < p → PowerSeries.coeff n g = x ^ n / (n.factorial : K)

theorem fact_ne {n : ℕ} (hn : n < p) : (n.factorial : K) ≠ 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.factorial_succ,Nat.cast_mul]
    exact mul_ne_zero (fun h => hn.not_ge (Nat.le_of_dvd (Nat.succ_pos _)
      ((ZMod.natCast_eq_zero_iff _ _).mp h))) (ih (by omega))

theorem ExpTo.one : ExpTo (0 : K) 1 := by
  intro n _
  cases n <;> simp [PowerSeries.coeff_one]

theorem ExpTo.mul {x y : K} {a b : S} (ha : ExpTo x a) (hb : ExpTo y b) :
    ExpTo (x+y) (a*b) := by
  intro n hn
  rw [PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => PowerSeries.coeff i a * PowerSeries.coeff j b),add_pow,Finset.sum_div]
  refine Finset.sum_congr rfl fun i hi => ?_
  have il : i ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  have hl : ((n.choose i : ℕ) : K) * i.factorial * (n-i).factorial = n.factorial := by
    rw [← Nat.cast_mul, ← Nat.cast_mul, Nat.choose_mul_factorial_mul_factorial il]
  rw [ha i (by omega),hb (n-i) (by omega),div_mul_div_comm]
  apply (div_eq_div_iff (mul_ne_zero (fact_ne (by omega)) (fact_ne (by omega)))
    (fact_ne hn)).mpr
  rw [← hl]
  ring

def seed (x : K) : S := PowerSeries.mk fun n => x^n / (n.factorial : K)

theorem seed_spec (x : K) : ExpTo x (seed x) :=
  fun _ _ => PowerSeries.coeff_mk _ _

theorem ExpTo.inv {x : K} {a : Sˣ} (ha : ExpTo x a) : ExpTo (-x) (↑(a⁻¹) : S) := by
  have h := ha.mul (seed_spec (-x))
  rw [add_neg_cancel] at h
  have hd : (PowerSeries.X : S)^p ∣ (a:S) * seed (-x) - 1 := by
    refine X_pow_dvd_iff.mpr fun n hn => ?_
    rw [map_sub, h _ hn, (ExpTo.one (p := p)) _ hn, sub_self]
  rw [← show (a:S) * (↑(a⁻¹) : S) = 1 from a.val_inv, ← mul_sub,
    a.isUnit.dvd_mul_left,X_pow_dvd_iff] at hd
  intro n hn
  have he := hd n hn
  rw [map_sub,sub_eq_zero] at he
  exact he.symm.trans (seed_spec _ _ hn)

theorem ExpTo.pow {x : K} {a : Sˣ} (ha : ExpTo x a) (n : ℕ) :
    ExpTo ((n:K) * x) (↑(a^n) : S) := by
  induction n with
  | zero => simpa using (ExpTo.one (p := p))
  | succ n ih =>
    rw [Nat.cast_succ,add_mul,one_mul,pow_succ,Units.val_mul]
    exact ih.mul ha

theorem ExpTo.zpow {x : K} {a : Sˣ} (ha : ExpTo x a) (n : ℤ) :
    ExpTo ((n:K) * x) (↑(a^n) : S) := by
  cases n with
  | ofNat n => simpa using ha.pow n
  | negSucc n =>
    convert (ha.pow (n+1)).inv using 1
    · push_cast
      ring

variable {k m : ℕ} {η : ℂ} {τ : Fin k → ℂ}

theorem free (hm : 0 < m) (hη : IsPrimitiveRoot η m) (t : Fin k → ℂ) :
    Module.Free ℤ (lattice η t) := by
  have hfin : Module.Finite ℤ (DirectSix.coeff η) := by
    rw [DirectSix.coeff,← Algebra.adjoin_singleton_eq_range_aeval]
    exact Module.Finite.of_fg (hη.isIntegral hm).fg_adjoin_singleton
  have : Module.Finite (DirectSix.coeff η) (lattice η t) :=
    Module.Finite.of_fg (Submodule.fg_span (Set.finite_range _))
  have : Module.Finite ℤ (lattice η t) := Module.Finite.trans (DirectSix.coeff η) _
  infer_instance

theorem lift_int {L : Type} [AddCommGroup L] [Module.Free ℤ L] (f : L →+ K) :
    ∃ F : L →+ ℤ, ∀ x, (F x : K) = f x := by
  obtain ⟨g,hg⟩ := Module.projective_lifting_property
    (Int.castAddHom K).toIntLinearMap f.toIntLinearMap ZMod.intCast_surjective
  exact ⟨g.toAddMonoidHom, fun x => LinearMap.congr_fun hg x⟩

theorem character {L : Type} [AddCommGroup L] [Module.Free ℤ L] (f : L →+ K) :
    ∃ e : Multiplicative L →* S, ∀ x, ExpTo (f x) (e (.ofAdd x)) := by
  obtain ⟨F,hF⟩ := lift_int f
  have hE : IsUnit (seed (1:K)) := isUnit_iff_constantCoeff.mpr (by simp [seed])
  let a := hE.unit
  let e : Multiplicative L →* S :=
    { toFun := fun x => (↑(a ^ (F x.toAdd)) : S)
      map_one' := by simp
      map_mul' := fun x y => by simp [zpow_add] }
  refine ⟨e, fun x => ?_⟩
  have ha : ExpTo (1:K) a := seed_spec _
  have ht := ha.zpow (F x)
  rw [hF,mul_one] at ht
  exact ht

open Matrix Hepta AddMonoidAlgebra

abbrev embed (F : Type) [Field F] :=
  algebraMap (PowerSeries F) (FractionRing (PowerSeries F))

/-- Only a single additive coordinate is required, which need not be an
eigenvector. This allows sums of opposite modes as well. -/
theorem specialize (hm : 0 < m) (hη : IsPrimitiveRoot η m)
    (b : Fin k → ℕ) (f : lattice η τ →+ K) :
    ∃ v : Fin m → Fin k → S,
      (∀ j i, ExpTo (f (gen η ^ j.val • entry η τ i)) (v j i)) ∧
      ((indexed m b v).map (embed K)).rank ≤ directRank m η b τ := by
  let L := lattice η τ
  let := free hm hη τ
  obtain ⟨g,hg⟩ := character f
  let V (j : Fin m) (i : Fin k) : AddMonoidAlgebra ℤ L := single (gen η ^ j.val • entry η τ i) 1
  let A := indexed m b V
  let inc := mapDomainRingHom ℤ L.subtype.toAddMonoidHom
  let e := intoFrac.comp inc
  have hin : Function.Injective inc :=
    mapDomain_injective (f:=fun z : L => (z:ℂ)) Subtype.val_injective
  have hei : Function.Injective e :=
    (IsFractionRing.injective Mass (FractionRing Mass)).comp hin
  have he : A.map e = (directMatrix m η b τ).map intoFrac := by
    unfold A directMatrix
    rw [map_indexed,map_indexed]
    congr 1
    funext j i
    unfold e inc V
    rw [RingHom.comp_apply,mapDomainRingHom_apply,mapDomain_single]
    congr 1
    change Hepta.X (((gen η ^ j.val : DirectSix.coeff η):ℂ)*τ i) = Hepta.X (η ^ j.val * τ i)
    rw [Subalgebra.coe_pow,gen_coe]
  let ev : AddMonoidAlgebra ℤ L →+* S :=
    liftNCRingHom (Int.castRingHom _) g (fun _ _ => Commute.all ..)
  refine ⟨fun j i => ev (V j i), ?_, ?_⟩
  · intro j i
    dsimp only [V,ev]
    rw [liftNCRingHom_single,map_one,one_mul]
    exact hg _
  · rw [← map_indexed ev b V, Matrix.map_map, directRank, ← he]
    exact Rank.specialize_rank A e hei ((embed K).comp ev)

theorem entry_zero {k p : ℕ} {η : ℂ} {τ : Fin k → ℂ} {i : Fin k}
    (f : lattice η τ →+ ZMod p) (hi : τ i = 0) : f (entry η τ i) = 0 := by
  rw [show entry η τ i = 0 from Subtype.ext hi,map_zero]

end Poly.DirectSix.Series
