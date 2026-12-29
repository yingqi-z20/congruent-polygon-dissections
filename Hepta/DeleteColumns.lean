module
public import Hepta.RankTheorem

@[expose] public section
noncomputable section
namespace Hepta
open Complex
open scoped ComplexConjugate

open Function Finset Matrix
variable {I J H : Type} [Fintype J]

/-- On these coordinates the Laurent-polynomial kernel surjects, integrally. -/
def Freely (A : Matrix I J Mass) (e : H → J) :=
  ∀ u : H → Mass, ∃ v : J → Mass, A *ᵥ v = 0 ∧ ∀ i, v (e i) = u i

variable {A : Matrix I J Mass} {e : H → J}

theorem freely_of_cardinal [Fintype H] [DecidableEq H] (K : H → J → Mass)
    (hk : ∀ i, A *ᵥ K i = 0) (he : ∀ i j, K i (e j) = if i=j then 1 else 0) :
    Freely A e := by
  intro u
  refine ⟨∑ i, u i • K i,?_,?_⟩
  · simp [mulVec_sum,mulVec_smul,hk]
  intro j
  simp [Pi.smul_apply,he]

theorem Freely.inj (h : Freely A e) : Injective e := by
  classical
  intro i j hij
  obtain ⟨v,_,hv⟩ := h (fun k => if i=k then 1 else 0)
  by_contra hn
  have he := hv i
  rw [hij,hv] at he
  simp [hn] at he

open Classical in
theorem Freely.delete [Fintype H] (h : Freely A e) (u : J → Mass) :
    ∃ v, A.submatrix id (Subtype.val (p:=fun j => j ∉ Set.range e)) *ᵥ v = A *ᵥ u := by
  classical
  obtain ⟨w,hw,he⟩ := h (u ∘ e)
  refine ⟨fun j => (u-w) j.val,?_⟩
  calc
    _ = A *ᵥ (u-w) := by
      funext i
      have hv : ∀ j : {j // j ∈ Set.range e}, A i j.val * (u-w) j.val=0 := by
        rintro ⟨_,k,rfl⟩
        simp [he]
      have ht := Fintype.sum_subtype_add_sum_subtype (· ∈ Set.range e) (fun j => A i j * (u-w) j)
      rw [sum_eq_zero (fun j _ => hv j),zero_add] at ht
      exact ht
    _ = _ := by rw [mulVec_sub,hw,sub_zero]

theorem Freely.budget [Fintype I] [Fintype H] {b : ℕ} (h : Freely A e)
    (hb : ∀ {T : Type} [Fintype T] (d : T → J), (∀ u, ∃ v, A.submatrix id d *ᵥ v = A *ᵥ u) →
      4*b ≤ nullity ((A.submatrix id d).map (collapse ℂ))) :
    4*b + Fintype.card H ≤ nullity (A.map (collapse ℂ)) := by
  classical
  let d := Subtype.val (p:=fun j => j ∉ Set.range e)
  have ht := hb d h.delete
  choose W hW using fun i => h.delete (Pi.single i 1)
  let B := Matrix.of fun i j => W j i
  have he : A.submatrix id d * B = A := by
    apply Matrix.ext_col
    intro j
    exact (hW j).trans (mulVec_single_one _ _)
  have hu := rank_mul_le_left ((A.submatrix id d).map (collapse ℂ)) (B.map (collapse ℂ))
  rw [← Matrix.map_mul,he] at hu
  have ha := rank_nullity (A.map (collapse ℂ))
  have hc := rank_nullity ((A.submatrix id d).map (collapse ℂ))
  have hf : Fintype.card {j // j ∈ Set.range e} = Fintype.card H :=
    (Fintype.card_congr (Equiv.ofInjective e h.inj)).symm
  rw [Fintype.card_subtype_compl,hf] at hc
  have := Fintype.card_le_of_injective e h.inj
  omega

end Hepta

