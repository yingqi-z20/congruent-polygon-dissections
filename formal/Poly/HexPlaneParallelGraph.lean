module

public import Poly.HexPlaneParallelValues

@[expose] public section

/-! Count the arrows pointing at the two-unit projection. Opposite
arrows cannot coexist. The resulting three-axis system forces a multiple
of two or three. -/

noncomputable section
namespace Poly.HexParallel
open HexArrows HexPair

variable {p m : ℕ}

private theorem three_axes (n : Axis → ℕ) (c : Axis → Axis → ℕ)
    (h : ∑ i, n i = p) (out : ∀ i, ∑ j, c i j = n i) (diag : ∀ i, c i i = 0)
    (cnt : ∀ i j, i ≠ j → n i + n j + c i j + c j i = p)
    (opp : ∀ i j, i ≠ j → c i j = 0 ∨ c j i = 0) : 2 ∣ p ∨ 3 ∣ p := by
  rw [Fin.sum_univ_three] at h
  have u := out 0
  have v := out 1
  have w := out 2
  rw [Fin.sum_univ_three,diag] at u v w
  have h₁ := cnt 0 1 (by decide)
  have h₂ := cnt 1 2 (by decide)
  have h₃ := cnt 2 0 (by decide)
  have e₁ := opp 0 1 (by decide)
  have e₂ := opp 1 2 (by decide)
  have e₃ := opp 2 0 (by decide)
  omega

namespace Model

variable (M : Model p 2 m) (v : Fin p → Axis)

def arrows (i j : Axis) := count (fun a => M.sweep a = i ∧ v a = j)

theorem outgoing (i : Axis) : ∑ j, M.arrows v i j = M.number i := by
  simp only [arrows,number,count_as_sum]
  rw [Finset.sum_comm]
  simp [ite_and,Finset.sum_ite_irrel]

theorem no_loops (hv : ∀ a, M.sweep a ≠ v a) (i : Axis) : M.arrows v i i = 0 := by
  apply Nat.eq_zero_of_not_pos
  intro hp
  unfold arrows at hp
  obtain ⟨a,h⟩ := count_pos.mp hp
  exact hv a (h.1.trans h.2.symm)

theorem asymmetric (he : ∀ a, M.value a (v a) = 2) (i j : Axis) (hij : i ≠ j) :
    M.arrows v i j = 0 ∨ M.arrows v j i = 0 := by
  by_contra! e
  unfold arrows at e
  obtain ⟨a,ha,hv⟩ := count_pos.mp (Nat.pos_of_ne_zero e.1)
  obtain ⟨b,hb,hw⟩ := count_pos.mp (Nat.pos_of_ne_zero e.2)
  exact Two.no_reverse (M := M) (a := a) (b := b) (by rwa [ha,hb])
    (by rw [hb,← hv,he]) (by rw [ha,← hw,he])

theorem count_pair (H : Two M) (hv : ∀ a, M.sweep a ≠ v a)
    (he : ∀ a, M.value a (v a) = 2) (i j : Axis) (hij : i ≠ j) :
    M.number i + M.number j + M.arrows v i j + M.arrows v j i = p := by
  have hs : ∑ a, M.sends i j a = (p:ℝ) := by
    apply mul_left_cancel₀ M.hw.ne'
    rw [M.send_sum hij,mul_comm M.w,H.width]
  apply Nat.cast_injective (R := ℝ)
  simp only [Nat.cast_add,number,arrows,count_cast _,← Finset.sum_add_distrib]
  refine Eq.trans (Finset.sum_congr rfl fun a _ => ?_) hs
  rw [sends,H.other_value (hv a) (he a),H.other_value (hv a) (he a)]
  by_cases hi : M.sweep a = i
  · simp [hi,hij]
  by_cases hj : M.sweep a = j
  · simp [hj,hij.symm]
  · simp [hi,hj]

include M in
theorem impossible (hp : p.Prime) (h : 3 < p) : False := by
  have H := M.two hp h
  choose v hv he using H.heavy hp h
  rcases three_axes M.number (M.arrows v) M.number_sum (M.outgoing v)
      (M.no_loops v hv) (M.count_pair v H hv he) (M.asymmetric v he) with e|e
  · obtain ⟨k,hk⟩ := e
    exact two_ne hp h k hk
  · obtain ⟨k,hk⟩ := e
    exact three_ne hp h k hk

end Model
end Poly.HexParallel
