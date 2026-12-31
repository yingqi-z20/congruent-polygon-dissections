module

public import Poly.HexPlanePairArithmetic
public import Poly.HexPlaneCopies
public import Poly.HexStripEquations

@[expose] public section

/-!
# Several parallel swept strips per congruent piece

A face (a,l) is the image, in copy a, of segment l of the prototype.
The map lane groups these segments according to their strip. In each
strip the lifted interval in the sweep direction is constant. The path
argument realizing this model is given in HexPlaneParallel.
-/

noncomputable section
namespace Poly.HexParallel
open HexStrip HexArrows Set

structure Model (p r m : ℕ) where
  T : Paving (2*3) (Faces p m)
  A : T.Axes
  C : Copies T
  w : ℝ
  hw : 0 < w
  mass : Fin m → ℝ
  lane : Fin m → Fin r
  first : Fin r → Fin m
  sweep : Fin p → Axis
  ha : ∀ t, |A.a t| = w
  hb : ∀ t : Faces p m, |A.b t| = mass t.2
  hu : ∀ t : Faces p m, A.U t = sweep t.1
  uniform : ∀ (a : Fin p) (l : Fin m) (x : ℝ),
    hit A (sweep a) x (a,l) ↔ hit A (sweep a) x (a,first (lane l))

variable {p r m : ℕ} {i j : Axis}
abbrev Row (p r : ℕ) := Fin p × Fin r

namespace Model
variable (M : Model p r m)

def total := ∑ l, M.mass l

def length (s : Fin r) := ∑ l, if M.lane l = s then M.mass l else 0

def column (s : Row p r) (j : Axis) :=
  ∑ l, if M.lane l = s.2 ∧ M.A.V (s.1,l) = j then M.mass l else 0

def value (a : Fin p) (j : Axis) :=
  ∑ l, if M.A.V (a,l) = j then M.mass l else 0

def sends (i j : Axis) (a : Fin p) :=
  (if M.sweep a = i then M.value a j else 0) + (if M.sweep a = j then M.value a i else 0)

def start (s : Row p r) := M.A.lo le_rfl (M.sweep s.1) (s.1,M.first s.2)

def meets (s : Row p r) (x : ℝ) :=
  hit M.A (M.sweep s.1) x (s.1,M.first s.2)

theorem meets_start (s) : M.meets s (M.start s) := ⟨le_rfl,M.A.strict ..⟩

theorem mass_pos (l : Fin m) : 0 < M.mass l := by
  let a : Fin p := ⟨0,(positive M.T).1⟩
  exact (abs_pos.mpr (M.A.hb (a,l))).trans_eq (M.hb (a,l))

include M in
theorem nonempty : 0 < r :=
  Nat.zero_lt_of_lt (M.lane ⟨0,(positive M.T).2⟩).isLt

theorem column_nonneg (s j) : 0 ≤ M.column s j := by
  refine Finset.sum_nonneg fun l _ => ?_
  split
  · exact (M.mass_pos l).le
  · exact le_rfl

theorem length_sum : ∑ s, M.length s = M.total := by
  unfold length total
  rw [Finset.sum_comm]
  simp

theorem column_sum (s) : ∑ j, M.column s j = M.length s.2 := by
  unfold column length
  rw [Finset.sum_comm]
  simp [ite_and,Finset.sum_ite_irrel]

theorem value_sum (a) : ∑ j, M.value a j = M.total := by
  unfold value total
  rw [Finset.sum_comm]
  simp

theorem columns (a j) : ∑ k, M.column (a,k) j = M.value a j := by
  unfold column value
  rw [Finset.sum_comm]
  simp [ite_and]

theorem perp (a l) : M.sweep a ≠ M.A.V (a,l) := by
  have e := M.A.distinct (a,l)
  rwa [M.hu] at e

@[simp] theorem empty_column (s) : M.column s (M.sweep s.1) = 0 := by
  simp [column,fun l => (M.perp s.1 l).symm]

@[simp] theorem empty_value (a) : M.value a (M.sweep a) = 0 := by
  simp [value,fun l => (M.perp a l).symm]

theorem permutes (a b : Fin p) : ∃ f : Equiv.Perm Axis,
    M.sweep b = f (M.sweep a) ∧ ∀ j, M.value b (f j) = M.value a j := by
  obtain ⟨f,hf⟩ := M.C.permutes M.A a b
  refine ⟨f,?_,fun j => ?_⟩
  · simpa only [M.hu] using (hf ⟨0,(positive M.T).2⟩).1
  · simp only [value,fun l => (hf l).2,f.injective.eq_iff]

theorem other (i : Axis) : ∃ a, M.sweep a ≠ i := by
  obtain ⟨j,k,hj,hk,hjk⟩ := (show ∀ i : Axis, ∃ j k : Axis, j ≠ i ∧ k ≠ i ∧ j ≠ k by decide) i
  rcases Grid.complete M.A hjk with ⟨t,ht,_⟩|⟨t,ht,_⟩
  · exact ⟨t.1,by rw [← M.hu t,ht]; exact hj⟩
  · exact ⟨t.1,by rw [← M.hu t,ht]; exact hk⟩

theorem area : (p:ℝ)*M.w*M.total = 3 := by
  simpa only [total,show Nat.choose 3 2 = 3 by decide,Nat.cast_ofNat] using
    M.A.area_equation le_rfl M.ha M.hb

theorem send_sum (hij : i ≠ j) : M.w * ∑ a, M.sends i j a = 1 := by
  have h := M.A.sum_rect le_rfl i j id id
  rw [ite_eq_right hij,id_eq,id_eq,sub_zero,mul_one,Fintype.sum_prod_type] at h
  rw [Finset.mul_sum]
  refine Eq.trans (Finset.sum_congr rfl fun a _ => ?_) h
  simp only [sends,value,Paving.Axes.rect,inc_id,M.ha,M.hb,M.hu,
    Finset.sum_add_distrib,mul_add]
  have e (x y : Axis) :
      M.w * (if M.sweep a = x then ∑ l, if M.A.V (a,l) = y then M.mass l else 0 else 0) =
      ∑ l, if x = M.sweep a ∧ y = M.A.V (a,l) then M.w * M.mass l else 0 := by
    by_cases hx : x = M.sweep a
    · simp [hx,Finset.mul_sum,eq_comm]
    · simp [hx,Ne.symm hx]
  rw [e,e]
  congr 1
  apply Finset.sum_congr rfl
  intro l _
  simp only [and_comm,mul_comm]

end Model
end Poly.HexParallel
