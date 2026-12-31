module

public import Poly.HexPlaneParallelWidth

@[expose] public section

/-! In projection (i,j), a line at X_i=x meets whole strips sweeping
along i and individual faces sweeping along j. The half-open convention
also deals with lines through vertices. -/

noncomputable section
namespace Poly.HexParallel.Model
open HexStrip HexArrows HexPair Set

variable {p r m : ℕ} {i j : Axis} {x : ℝ} (M : Model p r m)

instance (s : Row p r) (x : ℝ) : Decidable (M.meets s x) := by
  unfold meets hit; infer_instance

def part (i j : Axis) (x : ℝ) (s : Row p r) :=
  if M.sweep s.1 = i ∧ M.meets s x then M.column s j else 0

def front (i j : Axis) (x : ℝ) := ∑ s, M.part i j x s

theorem part_nonneg (i j x s) : 0 ≤ M.part i j x s := by
  unfold part
  split
  · exact M.column_nonneg _ _
  · exact le_rfl

private theorem front_sum (i j : Axis) (x : ℝ) :
    M.front i j x = ∑ t : Faces p m, if M.sweep t.1 = i ∧ M.A.V t = j ∧ M.meets (t.1,M.lane t.2) x
      then M.mass t.2 else 0 := by
  rw [front,Fintype.sum_prod_type,Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  have e (s : Fin r) : M.part i j x (a,s) =
      ∑ l, if M.lane l = s then
        (if M.sweep a = i ∧ M.A.V (a,l) = j ∧ M.meets (a,s) x then M.mass l else 0)
        else 0 := by
    unfold part column
    by_cases h : M.sweep a = i ∧ M.meets (a,s) x
    · simp [h.1,h.2,ite_and]
    · rw [ite_eq_right h]
      symm
      apply Finset.sum_eq_zero
      intro l _
      split_ifs <;> tauto
  simp_rw [e]
  rw [Finset.sum_comm]
  simp

private theorem forward_cut (t : Faces p m) :
    inc (cut x) ((M.T.coord le_rfl (M.A.U t)).F (M.T.p t)) (M.A.a t) =
      if M.meets (t.1,M.lane t.2) x then 1 else 0 := by
  rw [inc_endpoints]
  have e := M.uniform t.1 t.2 x
  rw [← M.hu t] at e
  have e' : hit M.A (M.A.U t) x t ↔ M.meets (t.1,M.lane t.2) x := by
    rw [meets,← M.hu t]
    exact e
  have h := cut_diff (M.A.strict le_rfl (M.A.U t) t) x
  rw [Paving.Axes.lo,Paving.Axes.hi,Paving.Axes.amount,ite_eq_left rfl] at h
  rw [h]
  simp only [hit,Paving.Axes.lo,Paving.Axes.hi,Paving.Axes.amount,↓reduceIte] at e'
  simp only [e']

private theorem line_piece (i j : Axis) (x : ℝ) (t : Faces p m) :
    M.A.rect le_rfl i j (cut x) id t =
      (if M.sweep t.1 = i ∧ M.A.V t = j ∧ M.meets (t.1,M.lane t.2) x then M.mass t.2 else 0) +
      (if ((M.A.U t = j ∧ M.A.V t = i) ∧
        x ∈ Ico (M.A.lo le_rfl i t) (M.A.hi le_rfl i t)) then 1 else 0) * M.w := by
  rw [Paving.Axes.rect,inc_id,inc_id,M.ha,M.hb]
  congr 1
  · by_cases h : i = M.A.U t ∧ j = M.A.V t
    · rw [ite_eq_left h,h.1,h.2,M.forward_cut,M.hu]
      simp
    · rw [ite_eq_right h,ite_eq_right]
      exact fun e => h ⟨e.1.symm.trans (M.hu t).symm,e.2.1.symm⟩
  · by_cases h : i = M.A.V t ∧ j = M.A.U t
    · have e : i ≠ M.A.U t := h.1 ▸ (M.A.distinct t).symm
      have hc := cut_diff (M.A.strict le_rfl i t) x
      rw [ite_eq_left h,inc_endpoints]
      simp only [Paving.Axes.hi,Paving.Axes.lo,Paving.Axes.amount,ite_eq_right e] at hc ⊢
      rw [hc]
      simp only [h.1.symm,h.2.symm,and_self,true_and]
    · rw [ite_eq_right h,ite_eq_right,zero_mul]
      exact fun e => h ⟨e.1.2.symm,e.1.1.symm⟩

theorem line (hij : i ≠ j) (x : ℝ) :
    M.front i j x + reverseLine M.A i j x * M.w =
      if x ∈ Ico (0:ℝ) 1 then 1 else 0 := by
  have h := M.A.sum_rect le_rfl i j (cut x) id
  rw [ite_eq_right hij,id_eq,id_eq,sub_zero,mul_one,cut_diff one_pos] at h
  simp_rw [M.line_piece] at h
  rw [Finset.sum_add_distrib,← Finset.sum_mul,← M.front_sum] at h
  unfold reverseLine hit
  rwa [count_cast]

theorem front_le (i j : Axis) (x : ℝ) : M.front i j x ≤ 1 := by
  by_cases hij : i = j
  · subst j
    have e (s) : M.part i i x s = 0 := by
      unfold part
      split
      · rename_i h
        rw [← h.1,M.empty_column]
      · rfl
    simp [front,e]
  have h := M.line hij x
  have h' := mul_nonneg (Nat.cast_nonneg (α := ℝ) (reverseLine M.A i j x)) M.hw.le
  split at h <;> linarith

theorem column_le_front {s : Row p r} (hs : M.meets s x) (j : Axis) :
    M.column s j ≤ M.front (M.sweep s.1) j x := by
  have e : M.part (M.sweep s.1) j x s = M.column s j := ite_eq_left ⟨rfl,hs⟩
  exact e ▸ Finset.single_le_sum (f := M.part (M.sweep s.1) j x)
    (fun t _ => M.part_nonneg _ _ _ t) (Finset.mem_univ s)

theorem column_le (s : Row p r) (j : Axis) : M.column s j ≤ 1 :=
  (M.column_le_front (M.meets_start s) j).trans (M.front_le ..)

theorem full {s : Row p r} (hs : M.column s j = 1) :
    M.start s ∈ Ico (0:ℝ) 1 ∧ reverseLine M.A (M.sweep s.1) j (M.start s) = 0 := by
  have h : M.sweep s.1 ≠ j := by
    rintro rfl
    rw [M.empty_column] at hs
    exact zero_ne_one hs
  have e := M.line h (M.start s)
  have h₁ := M.column_le_front (M.meets_start s) j
  let N := reverseLine M.A (M.sweep s.1) j (M.start s)
  have h₂ : (0:ℝ) ≤ N * M.w := mul_nonneg (Nat.cast_nonneg _) M.hw.le
  split at e
  · rename_i he
    have hz : (N:ℝ)*M.w = 0 := by linarith
    exact ⟨he,Nat.cast_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right M.hw.ne')⟩
  · linarith

theorem no_cross {s t : Row p r} (hst : M.sweep s.1 ≠ M.sweep t.1)
    (hs : M.column s (M.sweep t.1) = 1) (ht : M.column t (M.sweep s.1) = 1) : False := by
  obtain ⟨hx,h₁⟩ := M.full hs
  obtain ⟨hy,h₂⟩ := M.full ht
  obtain ⟨u,h|h,hu,hu'⟩ := Grid.crosses M.A hst hx hy
  · exact (Nat.ne_of_gt (show 0 < reverseLine M.A (M.sweep t.1) (M.sweep s.1) (M.start t)
      from count_pos.mpr ⟨u,h,hu'⟩)) h₂
  · exact (Nat.ne_of_gt (show 0 < reverseLine M.A (M.sweep s.1) (M.sweep t.1) (M.start s)
      from count_pos.mpr ⟨u,h,hu⟩)) h₁

end Poly.HexParallel.Model
