module

public import TrianglePieces.Statement
public import TrianglePieces.Construction

@[expose] public section

/-! The minimum number of triangles in one prototype. The lower bounds
apply to every dissection. The formula is attained whenever k divides 2n. -/
noncomputable section
namespace Poly.Pieces

variable {n k t : ℕ}

/-- Ceiling of a natural-number quotient for a positive divisor. -/
def ceilRatio (a b : ℕ) : ℕ := (a+b-1)/b

theorem ceilRatio_le_iff (hk : 0 < k) : ceilRatio n k ≤ t ↔ n ≤ k*t := by
  rw [ceilRatio,← Nat.lt_succ_iff,Nat.div_lt_iff_lt_mul hk,Nat.succ_mul,Nat.mul_comm t]
  omega

/-- The sharp bound in the divisibility cases of Theorem 3. -/
def triangleFormula (n k : ℕ) : ℕ :=
  if k = 1 then n-2 else if k = 2 then ceilRatio (n-2) 2 else ceilRatio n k

theorem triangleFormula_le (hn : 3 ≤ n) (h : HasTriangleCount n k t) :
    triangleFormula n k ≤ t := by
  obtain ⟨h₁,h₂,_⟩ := triangle_bounds hn h
  have hk : 0 < k := by by_contra! h; rw [show k = 0 by omega,zero_mul] at h₁; omega
  unfold triangleFormula
  split
  · next he => subst k; simpa only [one_mul] using h₁
  split
  · next he => subst k; exact (ceilRatio_le_iff (by decide : 0 < 2)).mpr h₁
  exact (ceilRatio_le_iff hk).mpr (h₂ (by omega))

private theorem covers_ceiling (hn : 3 ≤ n) (hk : 0 < k) (hd : k ∣ 2*n) :
    Nonempty (Diagram n k (ceilRatio n k)) := by
  by_cases he : k ∣ n
  · obtain ⟨d,he⟩ := he
    have hp : 0 < d := Nat.pos_of_dvd_of_pos ⟨k,he.trans (Nat.mul_comm _ _)⟩ (by omega)
    have e : ceilRatio n k = d := by
      apply le_antisymm ((ceilRatio_le_iff hk).mpr he.le)
      have h : n ≤ k * ceilRatio n k := (ceilRatio_le_iff hk).mp le_rfl
      exact Nat.le_of_mul_le_mul_left (he.ge.trans h) hk
    rw [e]
    exact (central_cover hn he).whole hp
  · have h₂ : 2 ∣ k := by
      by_contra h
      exact he ((Nat.prime_two.coprime_iff_not_dvd.mpr h).symm.dvd_of_dvd_mul_left hd)
    obtain ⟨m,hm⟩ := h₂
    obtain ⟨d,hd⟩ := hd
    have hm' : 0 < m := by omega
    have he : n = m*d := by
      rw [hm,Nat.mul_assoc] at hd
      exact Nat.mul_left_cancel (by decide : 0 < 2) hd
    have hp : 0 < d := Nat.pos_of_dvd_of_pos ⟨m,he.trans (Nat.mul_comm _ _)⟩ (by omega)
    have hk' : k = m*2 := by omega
    have hiff (t : ℕ) : ceilRatio n k ≤ t ↔ (d+1)/2 ≤ t := by
      rw [ceilRatio_le_iff hk,he,hk',Nat.mul_assoc]
      constructor
      · intro h
        have := Nat.le_of_mul_le_mul_left h hm'
        omega
      · intro h
        exact Nat.mul_le_mul_left m (show d ≤ 2*t by omega)
    have e : ceilRatio n k = (d+1)/2 :=
      le_antisymm ((hiff _).mpr le_rfl) ((hiff _).mp le_rfl)
    rw [e,hk']
    exact (central_cover hn he).halves hp

/-- An exact witness at the stated count, including odd n with k = 2. -/
theorem triangle_attained (hn : 3 ≤ n) (hd : k ∣ 2*n) :
    HasTriangleCount n k (triangleFormula n k) := by
  apply (hasTriangleCount_iff (by omega)).mpr
  have hk := Nat.pos_of_dvd_of_pos hd (by omega)
  unfold triangleFormula
  split
  · next he => subst k; exact (vertex_cover hn).whole (by omega)
  split
  · next he =>
      subst k
      rw [show ceilRatio (n-2) 2 = (n-2+1)/2 by unfold ceilRatio; omega]
      exact (vertex_cover hn).halves (by omega)
  exact covers_ceiling hn hk hd

/-- Theorem 3, exact minimum. IsLeast includes existence at the specified
count, as well as a comparison against every other admissible count. -/
theorem triangle_minimum (hn : 3 ≤ n) (hd : k ∣ 2*n) :
    IsLeast {t | HasTriangleCount n k t} (triangleFormula n k) :=
  ⟨triangle_attained hn hd, fun _ ht => triangleFormula_le hn ht⟩

/-- Equivalent form for a budget of at most t triangles per copy. -/
theorem triangle_budget_iff (hn : 3 ≤ n) (hd : k ∣ 2*n) :
    (∃ s ≤ t, HasTriangleCount n k s) ↔ triangleFormula n k ≤ t := by
  constructor
  · rintro ⟨s,hst,hs⟩
    exact (triangleFormula_le hn hs).trans hst
  · exact fun h => ⟨_,h,triangle_attained hn hd⟩

end Poly.Pieces
