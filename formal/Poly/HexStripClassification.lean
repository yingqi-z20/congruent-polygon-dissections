module

public import Poly.OctRank
public import Poly.HexStripOddWord
public import Poly.HexStripPaired

@[expose] public section

/-! Complete classification of congruent swept-strip dissections.
For odd side counts there are none. The square and hexagon are special.
From eight sides onwards the answer is determined by the parity of
half the number of sides. -/

namespace Poly
open HexStrip HexStrip.Rows

theorem octagon_strip_iff {k : ℕ} (hk : 0 < k) : StripDissection 8 k ↔ 8 ∣ k := by
  refine ⟨?_,StripDissection.full_axes (n := 4) (by decide) hk⟩
  intro h
  by_contra hn
  obtain ⟨w,N,hw,hN,outer⟩ := h.odd_word hn
  obtain ⟨G,_,g,z,hg,hz⟩ := word_witness w hw
  exact hz N hN (outer g z hg)

theorem even_polygon_strip_iff {n k : ℕ} (hn : 4 ≤ n) (hk : 0 < k) :
    StripDissection (2*n) k ↔ if Even n then 2*n ∣ k else n ∣ k := by
  rcases hn.eq_or_lt with e|e
  · subst n
    rw [ite_eq_left (by decide : Even 4)]
    exact octagon_strip_iff hk
  · exact StripDissection.classification e hk

/-- The number N is the actual number of sides of the frame. -/
theorem polygon_strip_iff {N k : ℕ} (hn : 3 ≤ N) :
    StripDissection N k ↔ 0 < k ∧ Even N ∧
      (N = 4 ∨
       (N = 6 ∧ (3 ∣ k ∨ ∃ s : ℕ, 2 ≤ s ∧ s^2 ∣ k)) ∨
       (8 ≤ N ∧ (if Even (N/2) then N ∣ k else N/2 ∣ k))) := by
  by_cases hk : 0 < k
  · rcases Nat.even_or_odd N with he|ho
    · rw [and_iff_right hk,and_iff_right he]
      obtain ⟨n,hn'⟩ := he
      rw [← two_mul] at hn'
      subst N
      by_cases h4 : n = 2
      · subst n
        exact iff_of_true (StripDissection.square hk) (Or.inl rfl)
      by_cases h6 : n = 3
      · subst n
        norm_num
        exact hexagon_strip_iff hk
      have hn4 : 4 ≤ n := by omega
      rw [or_iff_right (show 2*n ≠ 4 by omega),
        or_iff_right (fun e => (show 2*n ≠ 6 by omega) e.1),
        and_iff_right (by omega : 8 ≤ 2*n),Nat.mul_div_cancel_left n (by decide)]
      exact even_polygon_strip_iff hn4 hk
    · exact iff_of_false (fun h => h.not_odd hn ho)
        (fun h => Nat.not_even_iff_odd.mpr ho h.2.1)
  · exact iff_of_false (fun h => hk (h.pos hn)) (fun h => hk h.1)

end Poly
