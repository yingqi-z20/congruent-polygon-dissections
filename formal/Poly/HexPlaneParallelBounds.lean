module

public import Poly.HexPlaneParallelLine

@[expose] public section

/-! Strict length bounds and the p-grid of the two-strip case. -/

noncomputable section
namespace Poly.HexParallel
open HexStrip HexArrows HexPair Set

variable {p r m : ℕ} {i j k : Axis}

theorem third (hij : i ≠ j) : ∃ k : Axis, i ≠ k ∧ j ≠ k :=
  (show ∀ i j : Axis, i ≠ j → ∃ k : Axis, i ≠ k ∧ j ≠ k by decide) _ _ hij

theorem sum_axes {α : Type*} [AddCommMonoid α] (f : Axis → α)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    ∑ u, f u = f i + f j + f k := by
  have h : (Finset.univ : Finset Axis) = {k,i,j} := by
    ext x
    simp only [Finset.mem_univ,Finset.mem_insert,Finset.mem_singleton,true_iff]
    exact (show ∀ i j k x : Axis, i ≠ j → i ≠ k → j ≠ k → x = k ∨ x = i ∨ x = j
      by decide) _ _ _ _ hij hik hjk
  rw [h,Finset.sum_insert (by simp [hik.symm,hjk.symm]),Finset.sum_pair hij,add_comm]

theorem sum_le_two (f : Axis → ℝ) (h : f i = 0) (h' : ∀ j, f j ≤ 1) :
    (∑ j, f j) ≤ 2 := by
  obtain ⟨j,hij⟩ := (show ∀ i : Axis, ∃ j, i ≠ j by decide) i
  obtain ⟨k,hik,hjk⟩ := third hij
  rw [sum_axes f hij hik hjk,h]
  linarith [h' j,h' k]

theorem saturated (f : Axis → ℝ) (h : f i = 0) (h' : ∀ j, f j ≤ 1)
    (he : 2 ≤ ∑ j, f j) (hij : i ≠ j) : f j = 1 := by
  obtain ⟨k,hik,hjk⟩ := third hij
  rw [sum_axes f hij hik hjk,h] at he
  linarith [h' j,h' k]

namespace Model
variable (M : Model p r m)

theorem full_length {s : Row p r} (hs : 2 ≤ M.length s.2) (h : M.sweep s.1 ≠ j) :
    M.column s j = 1 :=
  saturated _ (M.empty_column s) (M.column_le s) ((M.column_sum s).symm ▸ hs) h

theorem length_lt (l : Fin r) : M.length l < 2 := by
  by_contra! hs
  let a : Fin p := ⟨0,(positive M.T).1⟩
  obtain ⟨b,hb⟩ := M.other (M.sweep a)
  exact M.no_cross (s := (b,l)) (t := (a,l)) hb
    (M.full_length hs hb) (M.full_length hs hb.symm)

theorem total_lt : M.total < 2*r := by
  have e : (∑ l, M.length l) < ∑ _l : Fin r, (2:ℝ) :=
    Finset.sum_lt_sum_of_nonempty ⟨⟨0,M.nonempty⟩,Finset.mem_univ _⟩ fun l _ => M.length_lt l
  rw [M.length_sum,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_comm] at e
  exact e

theorem bound (hp : p.Prime) (h : 3 < p) :
    ∃ k : ℕ, 0 < k ∧ 3*k < 2*r ∧ (p*k:ℝ)*M.w = 1 ∧ M.total = 3*k := by
  obtain ⟨k,hk,hq,e⟩ := M.ratios hp h
  refine ⟨k,hk,?_,hq,e⟩
  have he := M.total_lt
  rw [e] at he
  exact_mod_cast he

theorem apart {s t : Row p r} {x : ℝ} (hs : M.meets s x) (ht : M.meets t x)
    (he : M.sweep s.1 = M.sweep t.1) (h₁ : 1 < M.length s.2) (h₂ : 1 < M.length t.2) :
    s = t := by
  by_contra hn
  let f (i) := M.column s i + M.column t i
  let i := M.sweep s.1
  have hf : f i = 0 := by
    dsimp [f,i]
    rw [M.empty_column,he,M.empty_column,add_zero]
  have hle (j) : f j ≤ 1 := by
    have a : M.part i j x s = M.column s j := ite_eq_left ⟨rfl,hs⟩
    have b : M.part i j x t = M.column t j := ite_eq_left ⟨he.symm,ht⟩
    unfold f
    rw [← a,← b,← Finset.sum_pair hn]
    exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun u _ _ => M.part_nonneg i j x u)).trans (M.front_le i j x)
  have e := sum_le_two f hf hle
  unfold f at e
  rw [Finset.sum_add_distrib,M.column_sum,M.column_sum] at e
  linarith

end Model

structure Two (M : Model p 2 m) : Prop where
  width : (p:ℝ)*M.w = 1
  total : M.total = 3
  long : ∀ s, 1 < M.length s

theorem Model.two (M : Model p 2 m) (hp : p.Prime) (h : 3 < p) : Two M := by
  obtain ⟨k,hk,hb,hw,ht⟩ := M.bound hp h
  have he : k = 1 := by omega
  rw [he,Nat.cast_one,mul_one] at hw ht
  refine ⟨hw,ht,fun s => ?_⟩
  have hs := M.length_sum
  rw [Fin.sum_univ_two,ht] at hs
  rcases (show ∀ s : Fin 2, s = 0 ∨ s = 1 by decide) s with rfl|rfl <;>
    linarith [M.length_lt 0,M.length_lt 1]

namespace Two
variable {M : Model p 2 m} (H : Two M)
include H

theorem front_eq (s : Row p 2) (i : Axis) :
    M.front (M.sweep s.1) i (M.start s) = M.column s i := by
  rw [Model.front,Finset.sum_eq_single s]
  · exact ite_eq_left ⟨rfl,M.meets_start s⟩
  · intro t _ hne
    exact ite_eq_right fun e =>
      hne (M.apart e.2 (M.meets_start s) e.1 (H.long _) (H.long _))
  · simp

theorem column_grid (s : Row p 2) (i : Axis) : OnGrid p (M.column s i) := by
  by_cases he : M.sweep s.1 = i
  · rw [← he,M.empty_column]; exact .zero _
  have e := M.line he (M.start s)
  rw [H.front_eq] at e
  let n := reverseLine M.A (M.sweep s.1) i (M.start s)
  have hn : OnGrid p (n * M.w) := ⟨n,by rw [Int.cast_natCast,mul_left_comm,H.width,mul_one]⟩
  rw [eq_sub_of_add_eq e]
  apply OnGrid.sub _ hn
  split
  · exact .one _
  · exact .zero _

theorem value_grid (a : Fin p) (i : Axis) : OnGrid p (M.value a i) :=
  (M.columns a i) ▸ onGrid_sum (fun l => H.column_grid (a,l) i)

omit H in
theorem value_le (a : Fin p) (i : Axis) : M.value a i ≤ 2 := by
  rw [← M.columns,Fin.sum_univ_two]
  linarith [M.column_le (a,0) i,M.column_le (a,1) i]

end Two
end Poly.HexParallel
