module
public import Hepta.VertexHeight
public import Hepta.ModRank
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.RingTheory.Localization.FractionRing

@[expose] public section
noncomputable section
namespace Hepta
open Function Finset AddMonoidAlgebra

abbrev Frac := FractionRing Mass
abbrev intoFrac := algebraMap Mass Frac

theorem intoFrac_inj : Injective intoFrac := IsFractionRing.injective Mass Frac

def modFive : Mass →+* ZMod 5 := (Int.castRingHom _).comp weight

theorem surj_mod : Surjective modFive := by
  intro x
  exact ⟨(x.val:Mass),by rw [map_natCast,ZMod.natCast_zmod_val]⟩

@[simp] theorem mod_X (v) : modFive (X v) = 1 := by simp [modFive]

namespace Lat

variable {L : AddSubgroup ℂ}

def inc (L : AddSubgroup ℂ) : R L →+* Mass := mapDomainRingHom _ L.subtype

theorem injective (L) : Injective (inc L) :=
  mapDomain_injective (f := (L.subtype : L → ℂ)) Subtype.val_injective

@[simp] theorem inc_single (v : L) (a) : inc L (single v a) = single v.val a := by
  simp [inc,mapDomainRingHom_apply,mapDomain_single]

@[simp] theorem inc_mon (v : L) : inc L (mon v) = X v.val := inc_single _ _

theorem supported (x : Mass) (hx : (x.coeff.support:Set ℂ) ⊆ L) :
    x ∈ (inc L).range := by
  have he := sum_coeff_single x
  rw [Finsupp.sum] at he
  rw [← he]
  apply Subring.sum_mem
  intro v hv
  exact ⟨single ⟨v,hx hv⟩ (x.coeff v),inc_single _ _⟩

theorem lattice (A : Set Mass) (B : Set ℂ) (ha : A.Finite) (hb : B.Finite) :
    ∃ L : AddSubgroup ℂ, L.FG ∧ A ⊆ (inc L).range ∧ B ⊆ L := by
  let D := (⋃ x ∈ A, (x.coeff.support:Set ℂ)) ∪ B
  let L := AddSubgroup.closure D
  have hd : D.Finite := (ha.biUnion (fun x _ => Finset.finite_toSet _)).union hb
  refine ⟨L,(AddSubgroup.fg_iff _).mpr ⟨D,rfl,hd⟩,?_,fun _ h => AddSubgroup.subset_closure (.inr h)⟩
  intro x hx
  exact supported x (fun y hy => AddSubgroup.subset_closure (.inl
    (Set.mem_biUnion hx hy)))

def red (L : AddSubgroup ℂ) := modFive.comp (inc L)

theorem surj_red (L) : Surjective (red L) := by
  intro x
  exact ⟨(x.val:R L),by rw [map_natCast,ZMod.natCast_zmod_val]⟩

end Lat
end Hepta
