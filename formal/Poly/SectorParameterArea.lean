module

public import Poly.SectorParameterCounts

@[expose] public section

/-! Opposite sectors and the two class areas. Both signs of the first
coordinate are included, one on each side of the origin. -/

noncomputable section
namespace Poly.Lift.Restrict

variable {d k : ℕ} {T : Template} {A : Fin k → Move}

private theorem combine (hd : 2 ≤ d) (s x : ℕ) (w : ℝ) :
    (if x ≡ s [MOD 2*d] then w else 0) + (if x ≡ s+d [MOD 2*d] then w else 0) =
      if x ≡ s [MOD d] then w else 0 := by
  by_cases he : x ≡ s [MOD d]
  · rcases split_mod hd he with e|e
    · rw [ite_eq_left e,ite_eq_right (mod_ne_add hd e),ite_eq_left he,add_zero]
    · have h : ¬x ≡ s [MOD 2*d] := fun h => mod_ne_add hd h e
      rw [ite_eq_right h,ite_eq_left e,ite_eq_left he,zero_add]
  · have h₁ : ¬x ≡ s [MOD 2*d] := fun h => he (h.of_mul_left _)
    have h₂ : ¬x ≡ s+d [MOD 2*d] := fun h =>
      he (Nat.modEq_add_modulus_iff.mp (h.of_mul_left _))
    rw [ite_eq_right h₁,ite_eq_right h₂,ite_eq_right he,add_zero]

private theorem slot_pos (d : ℕ) (m : Move) (l : Label) (s : ℕ) :
    slot d m l ≡ s [MOD d] ↔ position m l.2 ≡ s [MOD d] := by
  have h : slot d m l ≡ position m l.2 [MOD d] := by
    apply Nat.ModEq.add_left
    split
    · exact Nat.add_modEq_left
    · rw [zero_add]
  exact ⟨h.symm.trans,h.trans⟩

private theorem quotient_mass (hd : 2 ≤ d) (T : Template) (m : Move) (s : ℕ) :
    (∑ l : Label, if slot d m l ≡ s [MOD 2*d] then labelArea d T l else 0) +
    (∑ l : Label, if slot d m l ≡ s+d [MOD 2*d] then labelArea d T l else 0) =
      ∑ b : Bool, if position m b ≡ s [MOD d] then classArea d T b else 0 := by
  rw [← Finset.sum_add_distrib]
  simp only [combine hd,slot_pos]
  rw [Fintype.sum_prod_type,Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  rw [Fintype.sum_bool,classArea]
  by_cases h : position m b ≡ s [MOD d] <;> simp [h]

private def vote (d : ℕ) (m : Move) (o : Bool) (j : ℕ) (b : Bool) : ℝ :=
  if m.turn ≡ j [MOD d] ∧ (m.flip ^^ o) = b then 1 else 0

private theorem vote_sum (d : ℕ) (A : Fin k → Move) (o : Bool) (j : ℕ) (b : Bool) :
    (coeff d A o j b : ℝ) = ∑ i, (vote d (A i) o j b + vote d (A i) o (j+1) (!b)) := by
  unfold coeff number vote
  rw [Nat.cast_add,Finset.sum_add_distrib,Finset.sum_boole,Finset.sum_boole]

private theorem entry (d : ℕ) (T : Template) (m : Move) (o : Bool) (j : ℕ) :
    (∑ b : Bool, if position m b ≡ j+1 [MOD d] then classArea d T b else 0) =
      (vote d m o j false + vote d m o (j+1) true) * classArea d T o +
      (vote d m o j true + vote d m o (j+1) false) * classArea d T (!o) := by
  have e : m.turn + 1 ≡ j + 1 [MOD d] ↔ m.turn ≡ j [MOD d] :=
    ⟨Nat.ModEq.add_right_cancel' 1,Nat.ModEq.add_right 1⟩
  cases o <;> cases h : m.flip <;> simp [position,h,vote,e] <;>
    split_ifs <;> ring

theorem coeff_area (hd : 2 ≤ d) (hl : Legal T A) (ht : Tiles d T A) (o : Bool) :
    ∃ C : ℝ, 0 < C ∧ ∀ j : ℕ,
      coeff d A o j false * classArea d T o + coeff d A o j true * classArea d T (!o) = C := by
  obtain ⟨B,hB,h⟩ := area_balance hd hl ht
  refine ⟨B+B,add_pos hB hB,fun j => ?_⟩
  rw [vote_sum,vote_sum,Finset.sum_mul,Finset.sum_mul,← Finset.sum_add_distrib]
  have e := congrArg₂ (·+·) (h (j+1)) (h (j+1+d))
  rw [← Finset.sum_add_distrib] at e
  simp only [quotient_mass hd,entry d T _ o] at e
  exact e.symm

end Poly.Lift.Restrict
