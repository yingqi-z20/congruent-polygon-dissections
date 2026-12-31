module

public import Poly.WindingDense
public import Poly.WindingEdge

@[expose] public section

/-! A positive triangle contributes one exactly on the interior side of
its three directed lines. Removing the three lines and the three verticals
through the vertices gives an open dense set of test points. -/

noncomputable section
namespace Poly.Winding
open Set Complex
open scoped Classical

variable {a b c z : ℂ}

/-- When the vertical line through the test point isolates vertex a,
the two crossed edges are ab and ca. Their signed areas A and C decide
the count. The barycentric identity forces B positive if both are positive
and rules out the case where both are negative. -/
private theorem two_crossings {A B C x y w : ℝ}
    (hs : 0 < A+B+C) (hr : x*B+y*C+w*A = 0) (ha : A ≠ 0) (hc : C ≠ 0)
    (hx : x < 0 ∧ 0 < y ∧ 0 < w ∨ 0 < x ∧ y < 0 ∧ w < 0) :
    hit A + hit C - 1 = if 0 ≤ A ∧ 0 ≤ B ∧ 0 ≤ C then (1:ℤ) else 0 := by
  rcases lt_or_gt_of_ne ha with ha|ha <;> rcases lt_or_gt_of_ne hc with hc|hc
  · have hb : 0 < B := by linarith
    rcases hx with ⟨hx,hy,hw⟩|⟨hx,hy,hw⟩
    · linarith only [hr,mul_neg_of_neg_of_pos hx hb,mul_neg_of_pos_of_neg hy hc,
        mul_neg_of_pos_of_neg hw ha]
    · linarith only [hr,mul_pos hx hb,mul_pos_of_neg_of_neg hy hc,mul_pos_of_neg_of_neg hw ha]
  · simp [hit,ha.not_ge,ha.not_gt,hc]
  · simp [hit,hc.not_ge,hc.not_gt,ha]
  · have hb : 0 ≤ B := by
      by_contra! hb
      rcases hx with ⟨hx,hy,hw⟩|⟨hx,hy,hw⟩
      · linarith only [hr,mul_pos_of_neg_of_neg hx hb,mul_pos hy hc,mul_pos hw ha]
      · linarith only [hr,mul_neg_of_pos_of_neg hx hb,mul_neg_of_neg_of_pos hy hc,
          mul_neg_of_neg_of_pos hw ha]
    simp [hit,ha,hc,ha.le,hb,hc.le]

private def Formula (z a b c : ℂ) : Prop :=
  edge z a b + edge z b c + edge z c a = if z ∈ tri a b c then (1:ℤ) else 0

private theorem same_side (hp : 0 < det (b-a) (c-a)) (hg : Good z a b c)
    (hab : a.re < z.re ↔ b.re < z.re) (hbc : b.re < z.re ↔ c.re < z.re) :
    Formula z a b c := by
  obtain ⟨ha,hb,hc,hA,hB,hC⟩ := hg
  have hn : z ∉ tri a b c := by
    intro hz
    obtain ⟨h₁,h₂,h₃⟩ := (mem_tri hp).mp hz
    have ha' := lt_of_le_of_ne h₁ hA.symm
    have hb' := lt_of_le_of_ne h₂ hB.symm
    have hc' := lt_of_le_of_ne h₃ hC.symm
    rcases lt_or_gt_of_ne ha with hx|hx
    · have hy : z.re < b.re := lt_of_le_of_ne (not_lt.mp (mt hab.mpr hx.not_gt)) hb
      have hw : z.re < c.re := lt_of_le_of_ne (not_lt.mp (mt hbc.mpr hy.not_gt)) hc
      linarith only [det_re a b c z,mul_pos (sub_pos.mpr hx) hb',mul_pos (sub_pos.mpr hy) hc',
        mul_pos (sub_pos.mpr hw) ha']
    · have hy := hab.mp hx
      have hw := hbc.mp hy
      linarith only [det_re a b c z,mul_neg_of_neg_of_pos (sub_neg.mpr hx) hb',
        mul_neg_of_neg_of_pos (sub_neg.mpr hy) hc',mul_neg_of_neg_of_pos (sub_neg.mpr hw) ha']
  rw [Formula,ite_eq_right hn,edge_same hab,edge_same hbc,edge_same (hab.trans hbc).symm]
  rfl

private theorem isolated (hp : 0 < det (b-a) (c-a)) (hg : Good z a b c)
    (hx : a.re < z.re ∧ z.re < b.re ∧ z.re < c.re ∨
      z.re < a.re ∧ b.re < z.re ∧ c.re < z.re) : Formula z a b c := by
  obtain ⟨_,_,_,hA,_,hC⟩ := hg
  have he : edge z a b + edge z b c + edge z c a =
      hit (det (b-a) (z-a)) + hit (det (a-c) (z-c)) - 1 := by
    rcases hx with ⟨ha,hb,hc⟩|⟨ha,hb,hc⟩
    · rw [edge_right ha hb,edge_same (iff_of_false hb.not_gt hc.not_gt),edge_left hc ha hC]
      ring
    · rw [edge_left ha hb hA,edge_same (iff_of_true hb hc),edge_right hc ha]
      ring
  have hs : 0 < det (b-a) (z-a) + det (c-b) (z-b) + det (a-c) (z-c) := by
    rwa [det_sum]
  rw [Formula,he,two_crossings hs (det_re a b c z) hA hC (by
    simpa only [sub_neg,sub_pos] using hx)]
  by_cases hz : z ∈ tri a b c
  · rw [ite_eq_left hz,ite_eq_left ((mem_tri hp).mp hz)]
  · rw [ite_eq_right hz,ite_eq_right (mt (mem_tri hp).mpr hz)]

private theorem adjacent (hp : 0 < det (b-a) (c-a)) (hg : Good z a b c)
    (hbc : b.re < z.re ↔ c.re < z.re) : Formula z a b c := by
  by_cases hab : a.re < z.re ↔ b.re < z.re
  · exact same_side hp hg hab hbc
  apply isolated hp hg
  obtain ⟨ha,hb,hc,_⟩ := hg
  rcases lt_or_gt_of_ne ha with ha|ha
  · have hy : b.re < z.re := by
      by_contra hn
      exact hab (iff_of_false ha.not_gt hn)
    exact Or.inr ⟨ha,hy,hbc.mp hy⟩
  · have hy : z.re < b.re := by
      exact lt_of_le_of_ne (not_lt.mp fun h => hab (iff_of_true ha h)) hb
    exact Or.inl ⟨ha,hy,lt_of_le_of_ne (not_lt.mp (mt hbc.mpr hy.not_gt)) hc⟩

private theorem rotate (h : Formula z b c a) : Formula z a b c := by
  rw [Formula,tri_rotate a b c] at h
  rw [Formula,← h]
  ring

theorem Good.rotate (hg : Good z a b c) : Good z b c a :=
  ⟨hg.2.1,hg.2.2.1,hg.1,hg.2.2.2.2.1,hg.2.2.2.2.2,hg.2.2.2.1⟩

/-- The endpoint-potential sum is the triangle indicator at every good point. -/
theorem triangle (hp : 0 < det (b-a) (c-a)) (hg : Good z a b c) :
    edge z a b + edge z b c + edge z c a = if z ∈ tri a b c then (1:ℤ) else 0 := by
  by_cases hbc : b.re < z.re ↔ c.re < z.re
  · exact adjacent hp hg hbc
  have hp' : 0 < det (c-b) (a-b) := by rwa [det_rotate]
  by_cases hca : c.re < z.re ↔ a.re < z.re
  · exact rotate (adjacent hp' hg.rotate hca)
  have hp'' : 0 < det (a-c) (b-c) := by rwa [det_rotate]
  have hab : a.re < z.re ↔ b.re < z.re := by tauto
  exact rotate (rotate (adjacent hp'' hg.rotate.rotate hab))

end Poly.Winding
