module

public import Poly.OrbitGroupsRows
public import Poly.OrbitGroupsTable

@[expose] public section

/-! Three groups on a hexagonal frame. The integer tests use strict
inequalities that have already been shown to hold for some orbit row. -/

namespace Poly.OrbitGroups.Grouping

variable {k : ℕ} {D : Dissection 6 k} (A : Grouping D 3)

private theorem sum_three (f : Fin 3 → ℕ) {i j l : Fin 3}
    (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) :
    ∑ t, f t = f i + f j + f l := by
  rw [Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;> fin_cases l <;> simp at * <;> omega

private theorem order_three (f : Fin 3 → ℕ) :
    ∃ i j l : Fin 3, i ≠ j ∧ i ≠ l ∧ j ≠ l ∧ f i ≤ f j ∧ f j ≤ f l := by
  rcases le_total (f 0) (f 1) with h|h
  · rcases le_total (f 1) (f 2) with e|e
    · exact ⟨0,1,2,by decide,by decide,by decide,h,e⟩
    rcases le_total (f 0) (f 2) with g|g
    · exact ⟨0,2,1,by decide,by decide,by decide,g,e⟩
    · exact ⟨2,0,1,by decide,by decide,by decide,g,h⟩
  · rcases le_total (f 0) (f 2) with e|e
    · exact ⟨1,0,2,by decide,by decide,by decide,h,e⟩
    rcases le_total (f 1) (f 2) with g|g
    · exact ⟨1,2,0,by decide,by decide,by decide,g,e⟩
    · exact ⟨2,1,0,by decide,by decide,by decide,g,h⟩

theorem sizes_in_table (hk : 11 ≤ k) (hc : k.Coprime 6)
    {i j l : Fin 3} (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l)
    (h₁ : A.size i ≤ A.size j) (h₂ : A.size j ≤ A.size l) :
    (A.size i,A.size j,A.size l) ∈ table k := by
  have hsum : A.size i + A.size j + A.size l = k :=
    (sum_three _ hij hil hjl).symm.trans A.size_sum
  have row (u) (hu : A.Row u) : A.size i*u i+A.size j*u j+A.size l*u l = 12 :=
    (sum_three (fun t => A.size t*u t) hij hil hjl).symm.trans hu
  have hc' : k.Coprime (2*6) := (hc.of_dvd_right (show 2 ∣ 6 by decide)).mul_right hc
  obtain ⟨u₁,hr₁,e₁⟩ := A.below (by decide) (by omega) hc' i
  obtain ⟨u₂,hr₂,e₂⟩ := A.above (by decide) (by omega) hc' i
  obtain ⟨u₃,hr₃,e₃⟩ := A.below (by decide) (by omega) hc' l
  obtain ⟨u₄,hr₄,e₄⟩ := A.above (by decide) (by omega) hc' l
  obtain ⟨u₅,hr₅,e₅⟩ := A.ratio (by decide) i j
  obtain ⟨u₆,hr₆,e₆⟩ := A.ratio (by decide) i l
  have ht : passes (A.size i) (A.size j) (A.size l) = true := by
    simp only [passes,hsum,Bool.and_eq_true]
    have good (u) (hu : A.Row u) {p : ℕ → ℕ → ℕ → Bool} (hp : p (u i) (u j) (u l) = true) :
        test (A.size i) (A.size j) (A.size l) p = true :=
      test_of_row (A.size_pos _) (A.size_pos _) (A.size_pos _) (row u hu) hp
    exact ⟨⟨⟨⟨⟨good _ hr₁ (decide_eq_true e₁),good _ hr₂ (decide_eq_true e₂)⟩,
      good _ hr₃ (decide_eq_true e₃)⟩,good _ hr₄ (decide_eq_true e₄)⟩,
      good _ hr₅ (decide_eq_true e₅)⟩,good _ hr₆ (decide_eq_true e₆)⟩
  rcases table_complete (A.size_pos i) h₁ h₂ (A.size_le (by decide) l)
    hsum hk hc ht with h|⟨hi,hj,hl⟩
  · exact h
  exfalso
  apply A.not_one_rest_full (by decide) (by omega) hi
  intro t ht'
  rcases (show t = j ∨ t = l by omega) with rfl|rfl
  · exact hj
  · exact hl

theorem triples (hk : 11 ≤ k) (hc : k.Coprime 6) :
    ∃ i j l : Fin 3, i ≠ j ∧ i ≠ l ∧ j ≠ l ∧
      (A.size i,A.size j,A.size l) ∈ table k := by
  obtain ⟨i,j,l,hij,hil,hjl,h₁,h₂⟩ := order_three A.size
  exact ⟨i,j,l,hij,hil,hjl,A.sizes_in_table hk hc hij hil hjl h₁ h₂⟩

theorem four_le {r : ℕ} (B : Grouping D r) (hk : 19 < k) (hc : k.Coprime 6) :
    4 ≤ r := by
  have hc' : k.Coprime (2*6) := (hc.of_dvd_right (show 2 ∣ 6 by decide)).mul_right hc
  have hr := B.three_le (by decide) (by omega) hc'
  by_contra! h
  obtain rfl : r = 3 := by omega
  obtain ⟨_,_,_,_,_,_,ht⟩ := B.triples (by omega) hc
  simp [table_empty hk] at ht

end Poly.OrbitGroups.Grouping
