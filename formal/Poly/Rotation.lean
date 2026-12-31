module

public import Poly.RotationIncidence

@[expose] public section

/-! Rotational symmetry bound for a congruent dissection. Double counting
aligned and vertex-only contacts gives the threshold 6n+2. -/

noncomputable section
namespace Poly.Rotation
open Set Hepta Complex

variable {n k m : ℕ} {c : ℂ}

private def degree (A : Fin n → Finset (Fin k)) (i : Fin k) :=
  (Finset.univ.filter (fun j => i ∈ A j)).card

private theorem sum_degree (A : Fin n → Finset (Fin k)) :
    ∑ i, degree A i = ∑ j, (A j).card := by
  have h (i : Fin k) : degree A i = ∑ j, if i ∈ A j then 1 else 0 := by
    rw [Finset.sum_boole,Nat.cast_id]; rfl
  simp_rw [h]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_boole,Nat.cast_id]
  simp

/-- Count a doubly occupied corner at the left end of its outgoing
edge. Charge a noncentral vertex contact at most twice. A central piece
can meet n sides, but at most two are selected on each side. -/
private theorem count (hn : 5 ≤ n) (A B : Fin n → Finset (Fin k))
    (Z : Fin k → Prop) [DecidablePred Z]
    (ha : ∀ j, 4 ≤ (A j).card) (hb : ∀ j, 6 ≤ (B j).card)
    (hz : ∀ j, ((B j).filter Z).card ≤ 2)
    (hA : ∀ i, degree A i ≤ 1)
    (hB : ∀ i, ¬Z i → degree B i ≤ 2)
    (hd : ∀ i j l, i ∈ A j → i ∈ B l → False) : 6*n+2 ≤ k := by
  let C (j) := (B j).filter Z
  have hm (i) : n*(2*degree A i + degree B i) ≤ 2*n + (n-2)*degree C i := by
    by_cases h : degree A i = 0
    · rw [h,mul_zero,zero_add]
      by_cases hi : Z i
      · have he : degree C i = degree B i := by simp [degree,C,hi]
        have hle : degree B i ≤ n := by
          simpa [degree] using Finset.card_le_univ (Finset.univ.filter (fun j => i ∈ B j))
        rw [he]
        have heq : n-2+2 = n := Nat.sub_add_cancel (by omega)
        nlinarith [congrArg (· * degree B i) heq]
      have ht := hB i hi
      nlinarith
    obtain ⟨j,hj⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero h)
    have he : degree B i = 0 := by
      rw [degree,Finset.card_eq_zero,Finset.eq_empty_iff_forall_notMem]
      exact fun l hl => hd i j l (Finset.mem_filter.mp hj).2 (Finset.mem_filter.mp hl).2
    rw [he,add_zero,← mul_assoc,mul_comm n 2]
    exact le_trans (by simpa using Nat.mul_le_mul_left (2*n) (hA i)) (Nat.le_add_right _ _)
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hm i)
  rw [← Finset.mul_sum,Finset.sum_add_distrib,← Finset.mul_sum,
      Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,sum_degree,sum_degree,sum_degree] at hsum
  have h₁ := Finset.sum_le_sum (s := Finset.univ) (fun j _ => ha j)
  have h₂ := Finset.sum_le_sum (s := Finset.univ) (fun j _ => hb j)
  have h₃ := Finset.sum_le_sum (s := Finset.univ) (fun j _ => hz j)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul] at hsum h₁ h₂ h₃
  have h₄ := Nat.mul_le_mul_left n (Nat.add_le_add (Nat.mul_le_mul_left 2 h₁) h₂)
  have h₅ := Nat.mul_le_mul_left (n-2) h₃
  change (n-2)*(∑ j, (C j).card) ≤ _ at h₅
  have heq : n-2+2 = n := Nat.sub_add_cancel (by omega)
  apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < n)
  nlinarith only [hsum,h₄,h₅,congrArg (· * n) heq]

/-- If there are at least three pieces and the full cyclic symmetry
survives, then there must be at least 6n+2 pieces. -/
theorem lower_bound (D : Dissection n k) (hn : 5 ≤ n) (hk : 3 ≤ k)
    (h : Symmetric n c D.P) : 6*n+2 ≤ k := by
  classical
  have hn' : 0 < n := by omega
  obtain ⟨_,H⟩ := configuration D (by omega) h
  obtain ⟨V⟩ := H.views
  choose J hJ hJ₁ hJ₂ using (fun j : Fin n => V.central_selection hn hk (vertex_mem hn' j))
  refine count hn (fun j => V.slots (vertex j)) J (fun i => D.f i c = 0)
    (fun j => V.slots_four hn hk (vertex_mem hn' j)) hJ₁ hJ₂ (V.slots_one hn hk) ?_ ?_
  · intro i hc
    apply le_trans _ (V.touches_two hn hc)
    apply Finset.card_le_card
    intro j hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hJ j (Finset.mem_filter.mp hj).2⟩
  intro i j l hi hl
  exact V.slots_no_hit hn (vertex_mem hn' j) (vertex_mem hn' l) hi (hJ l hl)

/-- Strict order bound in the stated range. -/
theorem order_lt (D : Dissection n k) (hn : 5 ≤ n) (hk : 3 ≤ k)
    (hkn : k < 6*n+2) (h : Symmetric m c D.P) : m < n := by
  refine (order_le D (by omega) h).lt_of_ne ?_
  rintro rfl
  exact hkn.not_ge (lower_bound D hn hk h)

/-- It suffices to assume closure under a single rotation through 2π/m.
The centre can be an arbitrary point in the plane. -/
theorem rotation (D : Dissection n k) (hn : 5 ≤ n) (hm : 0 < m)
    (h : ∀ z ∈ D.P, c + root m * (z-c) ∈ D.P) :
    m ≤ n ∧ (3 ≤ k → k < 6*n+2 → m < n) := by
  have hs := (symmetric_iff hm).mpr h
  exact ⟨order_le D (by omega) hs,fun hk hkn => order_lt D hn hk hkn hs⟩

end Poly.Rotation
