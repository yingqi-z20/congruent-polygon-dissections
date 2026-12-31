/- The specialization lemma and its two auxiliary lemmas are from
   ../../heptagon5/formal/Hepta/RankSpecialize.lean. We keep them in
   this namespace to avoid importing the seven-gon case analysis.
   See ../../heptagon5/formal/NOTICE and ../../heptagon5/formal/LICENSE. -/
module

public import Poly.DirectSixLast
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.RingTheory.Localization.FractionRing

@[expose] public section

/-! The shift of origin in the direct matrix and its specialization
from the translation module to the prime field of order 367. -/

noncomputable section
namespace Poly.DirectSix
namespace Rank
open Matrix Module Function

/-! Rank can only decrease under specialization. -/
variable {K R I J : Type*} [Field K] [CommRing R] [Fintype I] [Fintype J]

omit [Fintype I] in
theorem select_columns (A : Matrix I J K) :
    ∃ e : Fin A.rank → J, (A.submatrix id e).rank = A.rank := by
  classical
  obtain ⟨κ,j,hj,he,hli⟩ := exists_linearIndependent' K A.col
  let : Fintype κ := Fintype.ofInjective j hj
  have hc : Fintype.card κ = A.rank := by
    rw [← A.finrank_span_range_col,← he,finrank_span_eq_card hli]
  let v := (Fintype.equivFinOfCardEq hc).symm
  refine ⟨j ∘ v,?_⟩
  have hi : LinearIndependent K (A.submatrix id (j ∘ v)).col := hli.comp v v.injective
  rw [← finrank_span_range_col,finrank_span_eq_card hi,Fintype.card_fin]

theorem full_minor (A : Matrix I J K) :
    ∃ (r : Fin A.rank → I) (c : Fin A.rank → J), (A.submatrix r c).det ≠ 0 := by
  obtain ⟨c,hc⟩ := select_columns A
  let B := (A.submatrix id c)ᵀ
  have hb : B.rank = A.rank := (rank_transpose _).trans hc
  have hx : ∃ r : Fin A.rank → I, (B.submatrix id r).rank = A.rank := by
    exact (congrArg (fun n => ∃ r : Fin n → I, (B.submatrix id r).rank = n) hb).mp (select_columns B)
  obtain ⟨r,hr⟩ := hx
  have ht : (A.submatrix r c).rank = Fintype.card (Fin A.rank) := by
    rw [Fintype.card_fin,← Matrix.rank_transpose]
    exact hr
  exact ⟨r,c,((isUnit_iff_isUnit_det _).mp (mulVec_surjective_iff_isUnit.mp
    (mulVec_surjective_iff_rank_eq_card.mpr ht))).ne_zero⟩

theorem specialize_rank (A : Matrix I J R) {E : Type*} [Field E] (f : R →+* E)
    (hf : Injective f) (g : R →+* K) : (A.map g).rank ≤ (A.map f).rank := by
  obtain ⟨r,c,h⟩ := full_minor (A.map g)
  have hn : (A.submatrix r c).det ≠ 0 := by
    intro e
    exact h ((g.map_det (A.submatrix r c)).symm.trans (by rw [e,map_zero]))
  have h' : ((A.map f).submatrix r c).det ≠ 0 := by
    intro e
    exact hn (hf ((f.map_det (A.submatrix r c)).trans (e.trans (map_zero f).symm)))
  have hu := (A.map f).rank_submatrix_le r c
  rw [rank_of_det_ne_zero h',Fintype.card_fin] at hu
  exact hu

end Rank

open Hepta Matrix AddMonoidAlgebra
variable {k m : ℕ} {η : ℂ} {τ : Fin k → ℂ} {ρ : ZMod 61}

def indexed {A : Type*} [AddCommMonoid A] (m : ℕ) (b : Fin k → ℕ)
    (v : Fin m → Fin k → A) : Matrix (Fin m) (Fin m) A :=
  Matrix.of fun j l => ∑ i, if (j.val + b i) % m = l.val then v j i else 0

theorem map_indexed {A B : Type*} [CommRing A] [CommRing B] (e : A →+* B)
    (b : Fin k → ℕ) (v : Fin m → Fin k → A) :
    (indexed m b v).map e = indexed m b (fun j i => e (v j i)) := by
  ext j l
  simp [indexed,map_sum,apply_ite e]

def directMatrix (m : ℕ) (η : ℂ) (b : Fin k → ℕ) (t : Fin k → ℂ) :=
  indexed m b (fun j i => X (η^j.val * t i))

abbrev intoFrac := algebraMap Mass (FractionRing Mass)

def directRank (m : ℕ) (η : ℂ) (b : Fin k → ℕ) (t : Fin k → ℂ) :=
  ((directMatrix m η b t).map intoFrac).rank

theorem residual_rank (hm : η^m = 1) (b : Fin k → ℕ) (t : Fin k → ℂ) (a c : ℂ) :
    directRank m η b (residual (fun i => η^(b i)) t a c) = directRank m η b t := by
  let D (x : ℂ) := diagonal (fun j : Fin m => X (η^j.val * x))
  have hdet (x : ℂ) : IsUnit ((D x).map intoFrac).det := by
    rw [← Matrix.isUnit_iff_isUnit_det,← RingHom.mapMatrix_apply]
    exact IsUnit.map _ (Matrix.isUnit_diagonal.mpr (Pi.isUnit_iff.mpr fun _ => X_unit _))
  have he : directMatrix m η b (residual (fun i => η^(b i)) t a c) =
      D a * directMatrix m η b t * D c := by
    ext j l : 1
    unfold D directMatrix indexed
    rw [mul_diagonal,diagonal_mul,of_apply,of_apply,Finset.mul_sum,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    split
    · next h =>
      have hl : η^l.val = η^j.val * η^(b i) := by rw [← h,← reduce_power hm,pow_add]
      rw [X_mul,X_mul,hl]
      apply congrArg X
      unfold residual
      ring
    · simp
  unfold directRank
  rw [he,Matrix.map_mul,Matrix.map_mul,rank_mul_eq_left_of_isUnit_det _ _ (hdet c),
    rank_mul_eq_right_of_isUnit_det _ _ (hdet a)]

def value {L : Type*} [AddCommGroup L] (f : L →+ ZMod 61) :
    Multiplicative L →* ZMod 367 where
  toFun x := 47 ^ (f x.toAdd).val
  map_one' := by change 47 ^ (f 0).val = (1 : ZMod 367); rw [map_zero,ZMod.val_zero,pow_zero]
  map_mul' x y := by
    change 47 ^ (f (x.toAdd + y.toAdd)).val = (47:ZMod 367)^(f x.toAdd).val * 47^(f y.toAdd).val
    rw [map_add,ZMod.val_add,← reduce_power root367.pow_eq_one,pow_add]

def evaluate {L : Type*} [AddCommGroup L] (f : L →+ ZMod 61) :
    AddMonoidAlgebra ℤ L →+* ZMod 367 :=
  liftNCRingHom (Int.castRingHom _) (value f) (fun _ _ => Commute.all ..)

theorem eval_unit {L : Type*} [AddCommGroup L] (f : L →+ ZMod 61) (x : L) :
    evaluate f (single x 1) = 47 ^ (f x).val := by
  rw [evaluate,liftNCRingHom_single,map_one,one_mul]
  rfl

def finiteMatrix (m : ℕ) (ρ : ZMod 61) (b : Fin k → ℕ) (w : Fin k → ZMod 61) :=
  indexed m b (fun j i => (47 : ZMod 367) ^ (ρ^j.val * w i).val)

local instance : Fact (Nat.Prime 367) := ⟨by decide +kernel⟩

/-- The rank to check over F₃₆₇ cannot exceed the actual rank over
the fraction field of the group ring. No rationality assumption on τ. -/
theorem rank_le (m : ℕ) (b : Fin k → ℕ) {f : lattice η τ →+ ZMod 61}
    (hf : Compatible η τ ρ f) :
    (finiteMatrix m ρ b (fun i => f (entry η τ i))).rank ≤ directRank m η b τ := by
  let L := lattice η τ
  let V (j : Fin m) (i : Fin k) : AddMonoidAlgebra ℤ L := single (gen η ^ j.val • entry η τ i) 1
  let A := indexed m b V
  let inc := mapDomainRingHom ℤ L.subtype.toAddMonoidHom
  let e := intoFrac.comp inc
  have hin : Function.Injective inc :=
    mapDomain_injective (f:=fun z : L => (z:ℂ)) Subtype.val_injective
  have hei : Function.Injective e :=
    (IsFractionRing.injective Mass (FractionRing Mass)).comp hin
  have hs : A.map (evaluate f) = finiteMatrix m ρ b (fun i => f (entry η τ i)) := by
    unfold A finiteMatrix
    rw [map_indexed]
    congr 1
    funext j i
    exact (eval_unit _ _).trans (by rw [hf.power])
  have he : A.map e = (directMatrix m η b τ).map intoFrac := by
    unfold A directMatrix
    rw [map_indexed,map_indexed]
    congr 1
    funext j i
    unfold e inc V
    rw [RingHom.comp_apply,mapDomainRingHom_apply,mapDomain_single]
    congr 1
    change X (((gen η ^ j.val : coeff η):ℂ)*τ i) = X (η ^ j.val * τ i)
    rw [Subalgebra.coe_pow,gen_coe]
  rw [← hs,directRank,← he]
  exact Rank.specialize_rank A e hei (evaluate f)

end Poly.DirectSix
