module
public import Hepta.LinearForms

@[expose] public section
noncomputable section
namespace Hepta.Height
open Function MvPolynomial Finset

variable {R S J : Type*} [CommRing R] [CommRing S] [Algebra R S]

abbrev generated (R : Type*) [CommRing R] [Algebra R S] (Y : J → S) :=
  Algebra.adjoin R (Set.range Y)

def gen (R : Type*) [CommRing R] [Algebra R S] (Y : J → S) (j : J) :
    generated R Y := ⟨Y j,Algebra.subset_adjoin (Set.mem_range_self j)⟩

def relation (Y : J → S) (a : J → R) (j : J) : generated R Y :=
  gen R Y j - algebraMap R (generated R Y) (a j)

theorem generated_surject (Y : J → S) (a : J → R) :
    Surjective ((Ideal.Quotient.mk (Ideal.span (Set.range (relation Y a)))).comp
      (algebraMap R (generated R Y))) := by
  let B := Ideal.span (Set.range (relation Y a))
  let π := Ideal.Quotient.mk B
  let ι := algebraMap R (generated R Y)
  have hx (v : S) (hv : v ∈ generated R Y) : ∃ r, π (ι r) = π ⟨v,hv⟩ := by
    induction hv using Algebra.adjoin_induction with
    | mem z hz =>
      obtain ⟨j,rfl⟩ := hz
      refine ⟨a j,Eq.symm ?_⟩
      apply Ideal.Quotient.eq.mpr
      exact Ideal.subset_span (Set.mem_range_self (f := relation Y a) j)
    | algebraMap r => exact ⟨r,rfl⟩
    | add x y hx hy hu hv =>
      obtain ⟨u,hu⟩ := hu
      obtain ⟨v,hv⟩ := hv
      exact ⟨u+v,by rw [map_add,map_add,hu,hv,← map_add]; rfl⟩
    | mul x y hx hy hu hv =>
      obtain ⟨u,hu⟩ := hu
      obtain ⟨v,hv⟩ := hv
      exact ⟨u*v,by rw [map_mul,map_mul,hu,hv,← map_mul]; rfl⟩
  intro z
  obtain ⟨⟨x,hx'⟩,rfl⟩ := Ideal.Quotient.mk_surjective z
  exact hx x hx'

end Hepta.Height
