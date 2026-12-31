module

public import Poly.HexPlanePairEquation

@[expose] public section

/-!
# Two directed axis pairs per copy

The projection omitting direction i is exactly the one indexed by
`avoid i`. A simultaneous permutation of the three directions acts on
the two ordered pairs when we move the prototype.
-/

noncomputable section
namespace Poly.HexPair
open HexArrows

def avoid (i a b : Axis) := a ≠ i ∧ b ≠ i

instance (i a b : Axis) : Decidable (avoid i a b) := by unfold avoid; infer_instance

structure Layout (p : ℕ) where
  u : Fin p → Fin 2 → Axis
  v : Fin p → Fin 2 → Axis
  dif : ∀ a l, u a l ≠ v a l
  moves : ∀ a b, ∃ f : Equiv.Perm Axis, ∀ l, u b l = f (u a l) ∧ v b l = f (v a l)

variable {p : ℕ} {U V : ℝ}

theorem count_as_sum {ι : Type*} [Fintype ι] (F : ι → Prop) [DecidablePred F] :
    count F = ∑ i, if F i then 1 else 0 := by
  unfold count
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : F i <;> simp [h]

namespace Layout
variable (A : Layout p)

def N (F : Axis → Axis → Prop) (l : Fin 2) :=
  count (fun a => F (A.u a l) (A.v a l))

def E (l : Fin 2) (i : Axis) := A.N (avoid i) l

theorem sum (l : Fin 2) : ∑ i, A.E l i = p := by
  classical
  simp only [E,N,count_as_sum]
  rw [Finset.sum_comm]
  have e (a : Fin p) : (∑ i, if avoid i (A.u a l) (A.v a l) then 1 else 0) = 1 := by
    rw [Fin.sum_univ_three]
    exact (show ∀ u v : Axis, u ≠ v →
      (if avoid 0 u v then 1 else 0) + (if avoid 1 u v then 1 else 0) +
      (if avoid 2 u v then 1 else 0) = 1 by decide) _ _ (A.dif a l)
  trans ∑ _a : Fin p, 1
  · exact Finset.sum_congr rfl fun a _ => e a
  · simp

theorem total {z : ℝ} (unit : ∀ i, A.E 0 i*U + A.E 1 i*V = z) :
    (p:ℝ)*(U+V) = 3*z := by
  have h := Finset.sum_congr (rfl : (Finset.univ : Finset Axis) = _)
    (fun i _ => unit i)
  rw [Finset.sum_add_distrib,← Finset.sum_mul,← Finset.sum_mul,← Nat.cast_sum,← Nat.cast_sum,
    A.sum,A.sum,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at h
  push_cast at h
  rwa [mul_add]

theorem nonzero (hp : p.Prime) (h : 3 < p) {z : ℝ} (hz : z ≠ 0)
    (unit : ∀ i, A.E 0 i*U + A.E 1 i*V = z) : U ≠ 0 ∧ V ≠ 0 := by
  have he := A.total unit
  have eq := unit 0
  constructor
  · rintro rfl
    apply three_ne hp h (A.E 1 0)
    apply Nat.cast_injective (R := ℝ)
    apply mul_right_cancel₀ hz
    push_cast
    linear_combination (A.E 1 0 : ℝ) * he - (p:ℝ) * eq
  · rintro rfl
    apply three_ne hp h (A.E 0 0)
    apply Nat.cast_injective (R := ℝ)
    apply mul_right_cancel₀ hz
    push_cast
    linear_combination (A.E 0 0 : ℝ) * he - (p:ℝ) * eq

theorem separate (hp : p.Prime) (h : 3 < p)
    (unit : ∀ i, A.E 0 i*U + A.E 1 i*V = 1) (a : Fin p) (i : Axis) :
    ¬(avoid i (A.u a 0) (A.v a 0) ∧ avoid i (A.u a 1) (A.v a 1)) := by
  intro both
  have he : A.E 0 i = A.E 1 i := by
    unfold E N
    congr 1
    funext b
    obtain ⟨f,hf⟩ := A.moves a b
    apply propext
    simp only [(hf _).1,(hf _).2,avoid,ne_eq,← f.eq_symm_apply]
    exact (show ∀ x y z w i j : Axis, x ≠ y → z ≠ w → avoid i x y ∧ avoid i z w →
      ((x ≠ j ∧ y ≠ j) ↔ (z ≠ j ∧ w ≠ j)) by decide) _ _ _ _ _ _
        (A.dif a 0) (A.dif a 1) both
  exact not_equal hp h (by simpa using A.total unit) (unit i) he

def law (hp : p.Prime) (h : 3 < p)
    (unit : ∀ i, A.E 0 i*U + A.E 1 i*V = 1) : Law p where
  U := U
  V := V
  x := A.E 0
  y := A.E 1
  sumX := A.sum 0
  sumY := A.sum 1
  one := unit
  total := by simpa using A.total unit
  sep i := by
    classical
    unfold E N count
    rw [← Finset.sum_add_distrib]
    refine le_trans (b := ∑ _a : Fin p, 1) (Finset.sum_le_sum fun a _ => ?_) (by simp)
    have he := A.separate hp h unit a i
    split_ifs <;> first | decide | exact (he ⟨by assumption,by assumption⟩).elim

end Layout
end Poly.HexPair
