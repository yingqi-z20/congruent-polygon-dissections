module
public import Hepta.SieveRows

@[expose] public section
noncomputable section
namespace Hepta.Diagram
open Complex Jet
open scoped ComplexConjugate

open Function Matrix Module Finset
variable {g : Fin 5 → Placement} {m : ℕ} [NeZero m] (D : Diagram g m) {L : Layout 7}
variable {I K : Type} [Fintype I] [Fintype K]

def extend (N : Matrix K (Deck m) ℤ) : Matrix (Deck m ⊕ K) (Deck m) Mass :=
  fromRows D.matrix (Matrix.of fun k v => 5*(N k v:Mass))

def restricts (L : Layout 7) (B : Matrix I (Deck m) ℂ) : Prop :=
  ∀ u j z, B *ᵥ (fun v => ((L.boundary j (translateView u (D.col v))).coeff z:ℂ)) = 0

omit [Fintype K] in
theorem extend_endpoints (hg : L.realizes g) (N : Matrix K (Deck m) ℤ)
    (hn : ∀ u j, N.map (Int.castRingHom Mass) *ᵥ D.rotated L u j = 0)
    (u : Circle) (j : ℕ) :
    ∃ v, D.extend N *ᵥ v = Sum.elim (D.rhs u (root 7 ^ j)) 0 := by
  induction j with
  | zero => exact ⟨0, by rw [mulVec_zero]; funext i; cases i <;> simp [rhs]⟩
  | succ j ih =>
    obtain ⟨v,hv⟩ := ih
    refine ⟨D.rotated L u j + v,?_⟩
    rw [mulVec_add,hv,extend,fromRows_mulVec,step D hg]
    funext i
    cases i with
    | inl l => simp
    | inr k =>
      have ht := congrFun (hn u j) k
      simp only [mulVec,dotProduct,Matrix.map_apply,Int.coe_castRingHom,Pi.zero_apply] at ht
      simp [mulVec,dotProduct,mul_assoc,← mul_sum,ht]

theorem extend_bound (hg : L.realizes g) (h7 : 7 ∣ m) (N : Matrix K (Deck m) ℤ)
    (hn : ∀ u j, N.map (Int.castRingHom Mass) *ᵥ D.rotated L u j = 0) :
    4 * groups m ≤ nullity ((D.extend N).map intoFrac) := by
  let h := NeZero.pos m
  let y := fun a : Fin (groups m) => Cycle.basic h a.val
  have ha := endpoint_bound true (D.extend N)
    (fun a => Sum.elim (D.posMark (y a).val) 0) (fun a => Sum.elim (D.negMark (y a).val) 0)
    (fun a i => (root m)^a.val * root 7 ^ (i.val+1))
    (fun a => root m^a.val) (by
      intro j
      rw [Fintype.sum_sum_type,map_add]
      simp only [extend,fromRows_apply_inl,fromRows_apply_inr,D.columns,Matrix.of_apply]
      rw [← mul_sum,map_mul,map_ofNat,show (5:ZMod 5)=0 by decide,zero_mul,zero_add])
    (fun a => by simpa [Fintype.sum_sum_type] using D.marks h7 (y a))
    (direction_basis h) (by simp) (fun a i => by
      obtain ⟨v,hv⟩ := D.extend_endpoints hg N hn (y a).val (i.val+1)
      refine ⟨v,?_⟩
      rw [hv]
      funext j
      cases j with
      | inl j => rfl
      | inr k => simp)
  simp only [Fintype.card_fin,Counts,demand,ite_true] at ha
  have ht := rank_nullity ((D.extend N).map intoFrac)
  omega

end Hepta.Diagram

