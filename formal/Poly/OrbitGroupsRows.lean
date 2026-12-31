module

public import Poly.OrbitGroupsArea
public import Poly.OrbitGroupsArithmetic

@[expose] public section

/-! Integer rows on both sides of the mean and the two-group obstruction. -/

noncomputable section
namespace Poly.OrbitGroups.Grouping
variable {n k r : ℕ} {D : Dissection n k} (A : Grouping D r)

theorem below (hn : 3 ≤ n) (hk : 1 < k) (hc : k.Coprime (2*n)) (i : Fin r) :
    ∃ u, A.Row u ∧ k*u i < 2*n := by
  have hk' : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k by omega)
  obtain ⟨u,hu,h⟩ := A.somewhere_lt hn i i k 0 (2*n+1) (by linarith)
  simp only [zero_mul,add_zero] at h
  have he : k*u i < 2*n+1 := by exact_mod_cast h
  have hn' : k*u i ≠ 2*n := fun e => hk.ne' (hc.eq_one_of_dvd ⟨_,e.symm⟩)
  exact ⟨u,hu,by omega⟩

theorem above (hn : 3 ≤ n) (hk : 1 < k) (hc : k.Coprime (2*n)) (i : Fin r) :
    ∃ u, A.Row u ∧ 2*n < k*u i := by
  have hk' : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k by omega)
  obtain ⟨u,hu,h⟩ := A.somewhere_lt hn i i (-(k:ℝ)) 0 (1-2*(n:ℝ)) (by linarith)
  have he : 2*n < k*u i+1 := by
    exact_mod_cast (show 2*(n:ℝ) < (k:ℝ)*u i + 1 by linarith)
  have hn' : k*u i ≠ 2*n := fun e => hk.ne' (hc.eq_one_of_dvd ⟨_,e.symm⟩)
  exact ⟨u,hu,by omega⟩

theorem ratio (hn : 3 ≤ n) (i j : Fin r) :
    ∃ u, A.Row u ∧ u i < 2*u j := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  obtain ⟨u,hu,h⟩ := A.somewhere_lt hn i j 1 (-2) 0 (by linarith)
  exact ⟨u,hu,by exact_mod_cast (show (u i:ℝ) < 2*u j by linarith)⟩

theorem one_impossible (hn : 3 ≤ n) (hk : 1 < k) (hc : k.Coprime (2*n))
    (B : Grouping D 1) : False := by
  obtain ⟨u,hu,h⟩ := B.below hn hk hc 0
  have hs := B.size_sum
  rw [Fin.sum_univ_one] at hs
  rw [Row,Fin.sum_univ_one,hs] at hu
  exact h.ne hu

theorem two_impossible (hn : 3 ≤ n) (hk : n+2 < k) (hc : k.Coprime (2*n))
    (B : Grouping D 2) : False := by
  have hk' : 1 < k := by omega
  obtain ⟨u₁,h₁,hu₁⟩ := B.below hn hk' hc 0
  obtain ⟨u₂,h₂,hu₂⟩ := B.above hn hk' hc 0
  obtain ⟨u₃,h₃,hu₃⟩ := B.below hn hk' hc 1
  obtain ⟨u₄,h₄,hu₄⟩ := B.above hn hk' hc 1
  have hs := B.size_sum
  rw [Fin.sum_univ_two] at hs
  simp only [Row,Fin.sum_univ_two] at h₁ h₂ h₃ h₄
  rcases two_sizes (by omega) hk hc hs ⟨_,_,h₁,hu₁⟩ ⟨_,_,h₂,hu₂⟩
    ⟨_,_,h₃,hu₃⟩ ⟨_,_,h₄,hu₄⟩ with ⟨ha,hb⟩|⟨ha,hb⟩
  · exact B.not_one_rest_full hn hk' ha (fun j hj => by rwa [show j = 1 by omega])
  · exact B.not_one_rest_full hn hk' hb (fun j hj => by rwa [show j = 0 by omega])

include A in
theorem three_le (hn : 3 ≤ n) (hk : n+2 < k) (hc : k.Coprime (2*n)) :
    3 ≤ r := by
  have hr : 0 < r := Nat.zero_lt_of_lt (A.label ⟨0,by omega⟩).isLt
  by_contra! h
  rcases (show r = 1 ∨ r = 2 by omega) with rfl|rfl
  · exact one_impossible hn (by omega) hc A
  · exact two_impossible hn hk hc A

end Poly.OrbitGroups.Grouping
