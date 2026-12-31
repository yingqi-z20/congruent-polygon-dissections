module

public import Poly.HexPlanePairWeight

@[expose] public section

/-! The line counts use right-continuous step functions. They apply to
arbitrary offsets and require no generic-position choice of test lines. -/

noncomputable section
namespace Poly.HexPair
open HexStrip HexArrows

variable {p D : ℕ}

theorem Good.sum {ι : Type*} [Fintype ι] (hp : p.Prime)
    {f : ι → ℝ} (h : ∀ i, Good p (f i)) : Good p (∑ i, f i) := by
  classical
  induction (Finset.univ : Finset ι) using Finset.induction with
  | empty => exact ⟨1,hp.not_dvd_one,by rw [Finset.sum_empty]; exact .zero _⟩
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a).add hp ih

theorem stair_inc_grid {a : ℝ} (x : ℝ) (ha : OnGrid D |a|) :
    inc (stair D) x a = D*|a| := by
  have h := inc_endpoints id x a
  rw [inc_id] at h
  change |a| = max x (x+a) - min x (x+a) at h
  rw [inc_endpoints,h,stair_jump (h ▸ ha)]

namespace Model
variable (M : Model p)

private theorem residual (grid : ∀ l, OnGrid D (M.y l)) (i j : Axis) (t : Faces p 2) :
    OnGrid D (M.A.rect le_rfl i j id (stair D) t -
      D * (if i = M.A.U t ∧ j = M.A.V t then M.area t.2 else 0)) := by
  have hy : OnGrid D |M.A.b t| := M.hy t ▸ grid t.2
  rw [Paving.Axes.rect,inc_id,inc_id,stair_inc_grid _ hy,M.hx,M.hy,area]
  rw [show (M.x t.2 * ((D:ℝ) * M.y t.2)) = D * (M.x t.2 * M.y t.2) by ring,
    mul_ite,mul_zero,add_sub_cancel_left]
  split
  · obtain ⟨z,hz⟩ := stair_inc_int D ((M.T.coord le_rfl j).F (M.T.p t)) (M.A.a t)
    obtain ⟨r,hr⟩ := grid t.2
    exact ⟨r*z,by rw [hz,← mul_assoc,hr,Int.cast_mul]⟩
  · exact .zero _

theorem ordered (hp : p.Prime) (hd : ¬ p ∣ D) (grid : ∀ l, OnGrid D (M.y l))
    (i j : Axis) : Good p (∑ t, if i = M.A.U t ∧ j = M.A.V t then M.area t.2 else 0) := by
  have h := onGrid_sum (M.residual grid i j)
  rw [Finset.sum_sub_distrib,M.A.sum_rect,← Finset.mul_sum,stair_zero,stair_one] at h
  apply Good.cancel hp hd
  refine ⟨D,hd,?_⟩
  have h' : OnGrid D (if i = j then 0 else (id (1:ℝ) - id 0) * (D-0)) := by
    split
    · exact .zero _
    · exact ⟨(D:ℤ)*D,by simp⟩
  simpa only [sub_sub_cancel] using h'.sub h

theorem tests (hp : p.Prime) (good : ∀ l, Good p (M.y l)) :
    Layout.Tests p M.layout (M.area 0) (M.area 1) := by
  classical
  obtain ⟨n,hn,gn⟩ := good 0
  obtain ⟨m,hm,gm⟩ := good 1
  have hd : ¬ p ∣ m*n := mt hp.dvd_mul.mp (not_or.mpr ⟨hm,hn⟩)
  have grid (l : Fin 2) : OnGrid (m*n) (M.y l) := by
    rcases (show ∀ l : Fin 2, l = 0 ∨ l = 1 by decide) l with rfl|rfl
    · exact onGrid_scale m gn
    · rw [mul_comm]; exact onGrid_scale n gm
  intro F
  rw [M.weights F M.area]
  have e (t : Faces p 2) :
      (if F (M.A.U t) (M.A.V t) then M.area t.2 else 0) =
      ∑ i, ∑ j, if F i j then
        (if i = M.A.U t ∧ j = M.A.V t then M.area t.2 else 0) else 0 := by
    have r (i j : Axis) :
        (if F i j then (if i = M.A.U t ∧ j = M.A.V t then M.area t.2 else 0) else 0) =
        if i = M.A.U t then if j = M.A.V t then (if F i j then M.area t.2 else 0)
        else 0 else 0 := by split_ifs <;> first | rfl | tauto
    simp only [r]
    simp [Finset.sum_ite_irrel]
  simp_rw [e]
  rw [Finset.sum_comm]
  apply Good.sum hp
  intro i
  rw [Finset.sum_comm]
  apply Good.sum hp
  intro j
  rw [Finset.sum_ite_irrel]
  split
  · exact M.ordered hp hd grid i j
  · exact ⟨1,hp.not_dvd_one,by simp only [Finset.sum_const_zero]; exact .zero _⟩

end Model
end Poly.HexPair
