module

public import Poly.HexPlaneParallelBounds

@[expose] public section

/-!
# A whole copy contributes one and two units

For the common length x contributed to one projection, every copy
contributes one of 0, x, 3-x. Count in the projection omitting a chosen
copy, so both nonzero counts are strictly smaller than p.
-/

noncomputable section
namespace Poly.HexParallel
open HexArrows HexPair

variable {p m : ℕ} {x : ℝ} {i j k : Axis}

private theorem integer_of_difference {u v : ℕ} (hp : p.Prime)
    (hu : u < p) (hv : v < p) (h : u ≠ v)
    (hg : OnGrid p x) (hd : OnGrid 1 (u*x - v*x)) : OnGrid 1 x := by
  rcases lt_or_gt_of_ne h with hn|hn
  · have cop := hp.coprime_iff_not_dvd.mpr (show ¬ p ∣ v-u from
      fun h => hv.not_ge ((Nat.le_of_dvd (Nat.sub_pos_of_lt hn) h).trans (Nat.sub_le _ _)))
    apply hg.coprime cop
    obtain ⟨z,hz⟩ := hd
    exact ⟨-z,by rw [Int.cast_neg,← hz,Nat.cast_sub hn.le]; ring⟩
  · have cop := hp.coprime_iff_not_dvd.mpr (show ¬ p ∣ u-v from
      fun h => hu.not_ge ((Nat.le_of_dvd (Nat.sub_pos_of_lt hn) h).trans (Nat.sub_le _ _)))
    apply hg.coprime cop
    obtain ⟨z,hz⟩ := hd
    exact ⟨z,by rw [← hz,Nat.cast_sub hn.le]; ring⟩

private theorem smaller {F : Fin p → Prop} {a : Fin p} (he : ¬F a) : count F < p := by
  classical
  rw [count,← Finset.card_filter]
  have h := Finset.card_filter_le Finset.univ F
  have e := lt_of_le_of_ne h (fun h' => he (Finset.card_filter_eq_iff.mp h' a (Finset.mem_univ _)))
  simpa using e

private theorem three_values (hp : p.Prime) (h : 3 < p) (hl : 1 ≤ x) (hr : x ≤ 2)
    (hg : OnGrid p x) (f : Fin p → ℝ) (hs : ∑ b, f b = p)
    (hf : ∀ b, f b = 0 ∨ f b = x ∨ f b = 3-x)
    {a : Fin p} (ha : f a = 0) : x = 1 ∨ x = 2 := by
  let A b := f b = x
  let B b := f b ≠ x ∧ f b = 3-x
  have hA : count A < p := smaller (a := a) (by unfold A; linarith)
  have hB : count B < p := smaller (a := a) (by intro he; linarith [he.2])
  have he : (count A : ℝ)*x + count B*(3-x) = p := by
    classical
    rw [count_cast,count_cast,Finset.sum_mul,Finset.sum_mul,← Finset.sum_add_distrib,← hs]
    refine Finset.sum_congr rfl fun b _ => ?_
    by_cases e : f b = x
    · rw [ite_eq_left (show A b from e),ite_eq_right (show ¬ B b from fun h => h.1 e)]
      simp [e]
    · rw [ite_eq_right (show ¬A b from e)]
      rcases (hf b).imp_right (fun h => h.resolve_left e) with h₀|h₀
      · rw [ite_eq_right (show ¬B b by intro he; linarith [he.2])]
        simp [h₀]
      · rw [ite_eq_left (show B b from ⟨e,h₀⟩)]
        simp [h₀]
  have hn : count A ≠ count B := by
    intro e
    rw [e] at he
    apply three_ne hp h (count B)
    apply Nat.cast_injective (R := ℝ)
    push_cast
    linarith
  have hg' := integer_of_difference hp hA hB hn hg
    ⟨(p:ℤ) - 3 * count B,by push_cast;linarith⟩
  obtain ⟨z,hz⟩ := hg'
  rw [Nat.cast_one,one_mul] at hz
  rw [hz] at hl hr ⊢
  have hl' : 1 ≤ z := by exact_mod_cast hl
  have hr' : z ≤ 2 := by exact_mod_cast hr
  exact_mod_cast (show z = 1 ∨ z = 2 by omega)

namespace Two
variable {M : Model p 2 m} (H : Two M)
include H

theorem value_pair {a : Fin p} (hj : M.sweep a ≠ j) (hk : M.sweep a ≠ k) (hjk : j ≠ k) :
    M.value a j + M.value a k = 3 := by
  have h := M.value_sum a
  rwa [sum_axes _ hj hk hjk,M.empty_value,zero_add,H.total] at h

theorem value_one_two (hp : p.Prime) (h : 3 < p) (a : Fin p) (hj : M.sweep a ≠ j) :
    M.value a j = 1 ∨ M.value a j = 2 := by
  obtain ⟨k,hk,hjk⟩ := third hj
  have he := H.value_pair hj hk hjk
  have hl : 1 ≤ M.value a j := by linarith [value_le (M := M) a k]
  have hs : ∑ b, M.sends j k b = (p:ℝ) := by
    apply mul_left_cancel₀ M.hw.ne'
    rw [M.send_sum hjk,mul_comm M.w,H.width]
  have hc (b t) : M.value b t = 0 ∨ M.value b t = M.value a j ∨ M.value b t = 3-M.value a j := by
    obtain ⟨f,_,hf⟩ := M.permutes a b
    obtain ⟨t,rfl⟩ := f.surjective t
    rw [hf]
    have ht := (show ∀ i j k t : Axis, i ≠ j → i ≠ k → j ≠ k → t = i ∨ t = j ∨ t = k
      by decide) _ _ _ t hj hk hjk
    rcases ht with rfl|rfl|rfl
    · exact Or.inl (M.empty_value _)
    · exact Or.inr (.inl rfl)
    · exact Or.inr (.inr (eq_sub_of_add_eq' he))
  refine three_values hp h hl (value_le a j) (H.value_grid a j) _
    hs (fun b => ?_) (a := a) (by simp [Model.sends,hj,hk])
  by_cases hb : M.sweep b = j
  · simpa [Model.sends,hb,hjk] using hc b k
  by_cases hb' : M.sweep b = k
  · simpa [Model.sends,hb',hjk.symm] using hc b j
  · simp [Model.sends,hb,hb']

theorem heavy (hp : p.Prime) (h : 3 < p) (a : Fin p) :
    ∃ j : Axis, M.sweep a ≠ j ∧ M.value a j = 2 := by
  obtain ⟨j,hj⟩ := (show ∀ i : Axis, ∃ j, i ≠ j by decide) (M.sweep a)
  obtain ⟨k,hk,hjk⟩ := third hj
  rcases H.value_one_two hp h a hj with he|he
  · exact ⟨k,hk,by linarith [H.value_pair hj hk hjk]⟩
  · exact ⟨j,hj,he⟩

theorem other_value {a : Fin p} (hj : M.sweep a ≠ j) (hh : M.value a j = 2)
    (k : Axis) : M.value a k =
      if M.sweep a = k then 0 else 1 + if j = k then 1 else 0 := by
  by_cases he : M.sweep a = k
  · rw [ite_eq_left he,← he,M.empty_value]
  by_cases he' : j = k
  · rw [ite_eq_right he,ite_eq_left he',← he',hh]
    norm_num
  · rw [ite_eq_right he,ite_eq_right he']
    linarith [H.value_pair hj he he']

omit H in
theorem no_reverse {a b : Fin p} (hab : M.sweep a ≠ M.sweep b)
    (ha : M.value a (M.sweep b) = 2) (hb : M.value b (M.sweep a) = 2) : False := by
  have e (s : Fin p) (i : Axis) (h : M.value s i = 2) : M.column (s,0) i = 1 := by
    rw [← M.columns,Fin.sum_univ_two] at h
    linarith [M.column_le (s,0) i,M.column_le (s,1) i]
  exact M.no_cross (s := (a,0)) (t := (b,0)) hab (e _ _ ha) (e _ _ hb)

end Two
end Poly.HexParallel
