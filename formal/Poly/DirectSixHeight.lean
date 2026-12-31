/- The height and finite-support arguments adapt
   ../../heptagon5/formal/Hepta/{VertexHeight,SevenRank}.lean.
   See ../../heptagon5/formal/NOTICE and ../../heptagon5/formal/LICENSE. -/
module

public import Hepta.Lattice

@[expose] public section

/-! Simultaneous endpoints with arbitrary block sizes and reduction modulo 3.
Each block loses at most one independent relation on passing to a two-valued
family modulo a prime. The ordinary rank estimate then loses one further
dimension per right hand side. -/

noncomputable section
namespace Poly.DirectSix
open Hepta Hepta.Lat Function Finset Matrix Module

def modThree : Mass →+* ZMod 3 := (Int.castRingHom _).comp weight

@[simp] theorem mod_three_X (v) : modThree (X v) = 1 := by simp [modThree]

namespace Endpoint

variable {I J H : Type*} [Fintype I] [Fintype J] [Fintype H]
  {d : ℕ} [NeZero d] {L : AddSubgroup ℂ} (P : Ideal (R L)) [P.IsPrime]

def red3 (L : AddSubgroup ℂ) := modThree.comp (inc L)

variable (x : H → Fin d → L) (o : H → L)

def differences (x : H → Fin d → L) (o : H → L) (i : H × Fin d) : ℂ :=
  (x i.1 i.2).val - (o i.1).val

theorem height_many (hi : LinearIndependent ℚ (differences x o))
    (h : ∀ a i j,
      edge (x a i) (o a) * edge (-(x a j)) (-(o a)) -
      edge (x a j) (o a) * edge (-(x a i)) (-(o a)) ∈ P) :
    (↑((d-1) * Fintype.card H):ℕ∞) ≤ P.height := by
  classical
  have hp (a : H) : ∃ j, ∀ i, edge (x a i) (o a) ∈ P ∨ edge (x a i) (x a j) ∈ P := by
    by_cases he : ∀ i, edge (x a i) (o a) ∈ P
    · exact ⟨0,fun i => .inl (he i)⟩
    push Not at he
    obtain ⟨j,hj⟩ := he
    exact ⟨j,fun i => or_iff_not_imp_left.mpr (two_values P (h a j i) hj)⟩
  choose j hj using hp
  let v : H × Fin d → L := fun i =>
    x i.1 i.2 - (if edge (x i.1 i.2) (o i.1) ∈ P then o i.1 else x i.1 (j i.1))
  have hv (i : H × Fin d) : mon (v i) - 1 ∈ P := by
    apply diff_mem
    split
    · assumption
    · next he => exact (hj _ _).resolve_left he
  let W := Submodule.span ℚ (Set.range (fun i => (v i).val))
  let u := fun a => differences x o (a,j a)
  let U := Submodule.span ℚ (Set.range u)
  have hle : Submodule.span ℚ (Set.range (differences x o)) ≤ W ⊔ U := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    have hw : (v i).val ∈ W := Submodule.subset_span (Set.mem_range_self i)
    have hu : u i.1 ∈ U := Submodule.subset_span (Set.mem_range_self i.1)
    by_cases ht : edge (x i.1 i.2) (o i.1) ∈ P
    · exact Submodule.mem_sup_left (show differences x o i ∈ W from by
        simpa [v,ht,differences] using hw)
    refine Submodule.mem_sup.mpr ⟨_,hw,_,hu,?_⟩
    simp [v,ht,u,differences]
  have : FiniteDimensional ℚ W := Module.Finite.span_of_finite ℚ (Set.finite_range _)
  have : FiniteDimensional ℚ U := Module.Finite.span_of_finite ℚ (Set.finite_range _)
  have hw := Submodule.finrank_mono hle
  rw [finrank_span_eq_card hi,Fintype.card_prod,Fintype.card_fin] at hw
  have he := Submodule.finrank_sup_add_finrank_inf_eq W U
  have hu : finrank ℚ U ≤ Fintype.card H := finrank_range_le_card u
  have hh : (d-1) * Fintype.card H ≤ finrank ℚ W := by
    rw [Nat.sub_mul,Nat.one_mul,Nat.mul_comm]
    omega
  exact (show (↑((d-1) * Fintype.card H):ℕ∞) ≤ ↑(finrank ℚ W) by exact_mod_cast hh).trans
    (height_family P v hv)

def factor (x y o : L) : R L :=
  edge x o * edge (-y) (-o) - edge y o * edge (-x) (-o)

def total (I : Type*) [Fintype I] (R : Type*) [CommRing R] : (I → R) →ₗ[R] R :=
  ∑ i, LinearMap.proj i

@[simp] theorem total_eq {D : Type*} [CommRing D] (x : I → D) :
    total I D x = ∑ i, x i := by simp [total,LinearMap.sum_apply]

theorem lattice_bound (hf : L.FG) (A : Matrix I J (R L)) (e : H → I → R L)
    (x : H → Fin d → L) (o : H → L)
    (ha : ∀ j, red3 L (∑ i, A i j) = 0) (he : ∀ a, red3 L (∑ i, e a i) ≠ 0)
    (hi : LinearIndependent ℚ (differences x o))
    (hp : ∀ a i j, ∃ v, A *ᵥ v = factor (x a i) (x a j) (o a) • e a) :
    (A.map (inc L) |>.map intoFrac).rank + (d-1) * Fintype.card H ≤ Fintype.card J + Fintype.card H := by
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  let k := (d-1) * Fintype.card H
  let f := red3 L
  let m := RingHom.ker f
  have : IsNoetherianRing (R L) := noetherian hf
  have : m.IsPrime := RingHom.ker_isPrime _
  have hd (q : Ideal (R L)) (hq : q.IsPrime) (_ : q ≤ m)
      (hk : ∀ a b v, A *ᵥ v = b • e a → b ∈ q) : (k:ℕ∞) ≤ q.height := by
    have h (a i j) : factor (x a i) (x a j) (o a) ∈ q := by
      obtain ⟨v,hv⟩ := hp a i j
      exact hk a _ _ hv
    exact height_many q x o hi h
  have hcol (j) : f (total I _ (A.col j)) = 0 := by rw [total_eq]; exact ha j
  have hmark (a) : f (total I _ (e a)) ≠ 0 := by rw [total_eq]; exact he a
  have hn := Height.rank_bound A (intoFrac.comp (inc L)) (intoFrac_inj.comp (injective _))
    e (total I _) m hcol hmark hd
  exact hn

def minors (x y o : ℂ) : Mass :=
  (X x-X o)*(X (-y)-X (-o))-(X y-X o)*(X (-x)-X (-o))

theorem inc_factor {L : AddSubgroup ℂ} (x y o : L) :
    Lat.inc L (factor x y o) = minors x.val y.val o.val := by
  simp [factor,Lat.edge,minors]

omit [Fintype I] in
omit [NeZero d] in
theorem minor_of_endpoints (A : Matrix I J Mass) (e e' : I → Mass)
    (x : Fin d → ℂ) (o : ℂ)
    (hp : ∀ i, ∃ v, A *ᵥ v =
      (X (x i)-X o) • e + (X (-x i)-X (-o)) • e') (i j) :
    ∃ v, A *ᵥ v = minors (x i) (x j) o • e := by
  obtain ⟨u,hu⟩ := hp i
  obtain ⟨v,hv⟩ := hp j
  refine ⟨(X (-x j)-X (-o)) • u - (X (-x i)-X (-o)) • v,?_⟩
  rw [mulVec_sub,mulVec_smul,mulVec_smul,hu,hv]
  ext a : 1
  simp only [Pi.smul_apply,Pi.add_apply,Pi.sub_apply,smul_eq_mul,minors]
  ring


/-- Pass to the finite lattice generated by the data and all witnesses. -/
theorem endpoint_bound (A : Matrix I J Mass) (e e' : H → I → Mass)
    (x : H → Fin d → ℂ) (o : H → ℂ)
    (ha : ∀ j, modThree (∑ i, A i j) = 0) (he : ∀ a, modThree (∑ i, e a i) ≠ 0)
    (hi : LinearIndependent ℚ (fun i : H × Fin d => x i.1 i.2 - o i.1))
    (hp : ∀ a i, ∃ v, A *ᵥ v =
        (X (x a i)-X (o a)) • e a + (X (-x a i)-X (-(o a))) • e' a) :
    (A.map intoFrac).rank + (d-1) * Fintype.card H ≤ Fintype.card J + Fintype.card H := by
  classical
  choose V hV using (fun a => minor_of_endpoints A (e a) (e' a) (x a) (o a)
    (hp a))
  let r := fun v : I × J => A v.1 v.2
  let b := fun v : H × I => e v.1 v.2
  let u := fun v : H × Fin d × Fin d × J => V v.1 v.2.1 v.2.2.1 v.2.2.2
  let z := fun v : H × Fin d => x v.1 v.2
  obtain ⟨L,hf,h₁,h₂⟩ := Lat.lattice
    (Set.range r ∪ Set.range b ∪ Set.range u) (Set.range z ∪ Set.range o)
    (((Set.finite_range _).union (Set.finite_range _)).union (Set.finite_range _))
    ((Set.finite_range _).union (Set.finite_range _))
  have hA (i j) : ∃ t, Lat.inc L t = A i j :=
    h₁ (.inl (.inl (Set.mem_range_self (i,j))))
  have hB (a i) : ∃ t, Lat.inc L t = e a i :=
    h₁ (.inl (.inr (Set.mem_range_self (a,i))))
  have hU (a i j k) : ∃ t, Lat.inc L t = V a i j k :=
    h₁ (.inr (Set.mem_range_self (a,i,j,k)))
  choose T hT using hA
  choose g hg using hB
  choose W hW using hU
  let A' := Matrix.of T
  let x' (a i) : L := ⟨x a i,h₂ (.inl (Set.mem_range_self (a,i)))⟩
  let o' (a) : L := ⟨o a,h₂ (.inr (Set.mem_range_self a))⟩
  have hu : A'.map (Lat.inc L) = A := Matrix.ext hT
  rw [← hu]
  apply lattice_bound hf A' g x' o' _ _ hi
  · intro a i j
    refine ⟨W a i j,?_⟩
    ext l : 1
    apply Lat.injective L
    simp only [mulVec,dotProduct,map_sum,map_mul,Pi.smul_apply,smul_eq_mul,inc_factor,hg,
      A',Matrix.of_apply,hT,hW]
    exact congrFun (hV a i j) l
  · intro j
    simp only [red3,RingHom.comp_apply,map_sum,A',Matrix.of_apply,hT]
    simpa only [map_sum] using ha j
  · intro a
    simp only [red3,RingHom.comp_apply,map_sum,hg]
    simpa only [map_sum] using he a

end Endpoint
end Poly.DirectSix
