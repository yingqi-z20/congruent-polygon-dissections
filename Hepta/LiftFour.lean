module
public import Hepta.LiftThree

@[expose] public section
noncomputable section
namespace Hepta.Gr
open Finset

/-! The four-against-one determinant. A norm-one sum of four terms is
itself a single monomial. Subtracting it gives a relation of length five. -/
variable {f : Fin 5 → R} {d : Fin 5 → ℚ} {s t : Finset (Fin 5)}

theorem lift_four_sums (hc : sᶜ = t) (ht : t.card = 1)
    (hp : ∀ i, Pulse (f i)) (hg : ∀ i, At (f i) (d i))
    (hne : ¬(Uniform d s ∧ Uniform d t))
    (h : N (∑ i ∈ s, f i) = N (∑ i ∈ t, f i)) :
    N (∑ i ∈ s, f i ^ 7) = N (∑ i ∈ t, f i ^ 7) := by
  obtain ⟨j,rfl⟩ := card_eq_one.mp ht
  simp only [sum_singleton,(hp j).N_eq] at h
  let a := ∑ i ∈ s, f i
  have ha : Pulse a := h
  obtain ⟨r,hr⟩ := at_of_unit ha.unit
  let g := fun i => if i ∈ s then f i else -a
  let e := fun i => if i ∈ s then d i else r
  have h₁ (i) : Pulse (g i) := by unfold g; split; exact hp i; exact ha.neg
  have h₂ (i) : At (g i) (e i) := by
    unfold g e
    split_ifs
    · exact hg i
    · exact hr.neg
  have hj : j ∉ s := mem_compl.mp (by simp [hc])
  have hs (k : ℕ) : ∑ i, (g i)^k = (∑ i ∈ s, (f i)^k) + (-a)^k := by
    rw [← sum_add_sum_compl s,hc,sum_singleton,show g j = -a from ite_eq_right hj]
    congr 1
    apply sum_congr rfl
    intro i hi
    simp [g,hi]
  have hz : ∑ i, g i = 0 := by simpa [a] using hs 1
  have hd : ¬Uniform d s := fun hu => hne ⟨hu,by simp [Uniform]⟩
  unfold Uniform at hd
  push Not at hd
  obtain ⟨i,hi,l,hl,hil⟩ := hd
  have he : e i ≠ e l := by simp [e,hi,hl,hil]
  have hlift := (split_five (by decide) h₁ h₂ hz he).2.2
  rw [hs 7,Odd.neg_pow (by decide : Odd 7),← sub_eq_add_neg,sub_eq_zero] at hlift
  rw [hlift,(ha.pow _).N_eq,sum_singleton,((hp _).pow _).N_eq]

theorem lift_det (hc : sᶜ = t) (hs : s.Nonempty) (ht : t.Nonempty)
    (hp : ∀ i, Pulse (f i)) (hg : ∀ i, At (f i) (d i))
    (hne : ¬(Uniform d s ∧ Uniform d t))
    (h : N (∑ i ∈ s, f i) = N (∑ i ∈ t, f i)) :
    N (∑ i ∈ s, f i ^ 7) = N (∑ i ∈ t, f i ^ 7) := by
  have he : s.card + t.card = 5 := by
    rw [← hc,card_compl,Fintype.card_fin]
    have hle := card_le_univ s
    rw [Fintype.card_fin] at hle
    omega
  have h₁ := card_pos.mpr hs
  have h₂ := card_pos.mpr ht
  have hc' : tᶜ = s := by rw [← hc,compl_compl]
  have hne' := mt And.symm hne
  rcases (by omega : s.card = 1 ∨ s.card = 2 ∨ t.card = 2 ∨ t.card = 1) with e|e|e|e
  · exact (lift_four_sums hc' e hp hg hne' h.symm).symm
  · exact (lift_three_sums (by omega : t.card = 3) e hp hg hne' h.symm).symm
  · exact lift_three_sums (by omega : s.card = 3) e hp hg hne h
  · exact lift_four_sums hc e hp hg hne h

end Hepta.Gr
