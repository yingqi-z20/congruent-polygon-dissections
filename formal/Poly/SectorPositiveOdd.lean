module

public import Poly.SectorModel
public import Poly.OddHalf

@[expose] public section

/-! The construction for an odd number of opposite pairs uses only
direct rotations and a shift by one third. The signed chart chosen for a
fragment remains the same at both allowed shifts. -/

noncomputable section
namespace Poly.Lift
open Set Hepta Complex
open scoped ComplexConjugate

variable {d : ℕ}

private def oddMove (m : OddHalf.Move d) : Move :=
  ⟨2*m.2.val + (if m.1 = 1 then d else 0),false,if m.1 = 2 then 1/3 else 0⟩

private def oddTag (j : Bool × Bool) : Label := (!j.1,!j.2)

private theorem odd_action (hd : 3 ≤ d) (m : OddHalf.Move d) :
    action (2*d) (oddMove m) = OddHalf.place m := by
  apply IsometryEquiv.ext
  intro z
  rcases m with ⟨j,i⟩
  fin_cases j
  · simp [action_apply,oddMove,OddHalf.spoke,pow_mul]
  · simp [action_apply,oddMove,OddHalf.spoke,pow_add,pow_mul,root_half (by omega : 2 ≤ d)]
  · simp [action_apply,oddMove,OddHalf.spoke,pow_mul,add_comm]

private theorem odd_legal (m : OddHalf.Move d) (j : Bool × Bool) (z : ℂ)
    (hz : z ∈ OddHalf.part (2*d) j) :
    z + ((oddMove m).shift : ℂ) ∈ mark (2*d) (oddTag j) '' triangle := by
  let s := (oddMove m).shift
  have hs : 0 ≤ s ∧ s ≤ 1/3 := by
    simp only [s,oddMove]
    split <;> norm_num
  have hr : (root (2*d))⁻¹ = conj (root (2*d)) := inv_eq_conj (cis_norm _)
  rcases j with ⟨b,t⟩
  cases b
  · change z ∈ (fun p => -OddHalf.chart (2*d) t p) '' OddHalf.halfLayer 2 at hz
    obtain ⟨⟨x,y⟩,hp,rfl⟩ := hz
    refine ⟨(x-s,y),?_,?_⟩
    · simp only [OddHalf.halfLayer,triangle,mem_ofPred_eq] at hp ⊢
      exact ⟨by linarith,by linarith,by linarith⟩
    · cases t <;> simp [mark_apply,oddTag,OddHalf.chart,OddHalf.side,hr,s] <;> ring
  · change z ∈ OddHalf.chart (2*d) t '' OddHalf.halfLayer 0 at hz
    obtain ⟨⟨x,y⟩,hp,rfl⟩ := hz
    refine ⟨(x+s,y),?_,?_⟩
    · simp only [OddHalf.halfLayer,triangle,mem_ofPred_eq] at hp ⊢
      exact ⟨by linarith,by linarith,by linarith⟩
    · cases t <;> simp [mark_apply,oddTag,OddHalf.chart,OddHalf.side,hr,s] <;> ring

theorem odd_half (hd : 3 ≤ d) (ho : Odd d) : Model (2*d) (3*d) := by
  apply model_of_fragments (by omega : 2 ≤ d) rfl (ι := OddHalf.Move d)
    (by simp [OddHalf.Move]) (OddHalf.part (2*d)) (OddHalf.part_cell (by omega))
    oddTag oddMove ⟨(0,⟨0,by omega⟩),rfl⟩ odd_legal
  simp_rw [odd_action hd]
  exact OddHalf.prototype_tiling hd ho

end Poly.Lift
