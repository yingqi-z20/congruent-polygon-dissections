module

public import Poly.HexPlanePairLayout

@[expose] public section

/-! The six directed axis pairs. A test that agrees on the two arrows
of each copy must take the same truth value on all copies. Thus a common
source or target is impossible. A path can use only a single cyclic order. -/

noncomputable section
namespace Poly.HexPair
open HexArrows

variable {p : ℕ} {U V : ℝ}

theorem count_constant {F : Fin p → Prop} (hd : p ∣ count F) :
    (∀ a, F a) ∨ (∀ a, ¬F a) := by
  classical
  by_cases h : 0 < count F
  · left
    have he : count F = p := by
      refine le_antisymm ?_ (Nat.le_of_dvd h hd)
      rw [count,← Finset.card_filter]
      simpa using Finset.card_filter_le Finset.univ F
    rw [count,← Finset.card_filter] at he
    have he' := he.trans (show p = (Finset.univ : Finset (Fin p)).card by simp)
    exact fun a => Finset.card_filter_eq_iff.mp he' a (Finset.mem_univ _)
  · exact Or.inr fun a ha => h (count_pos.mpr ⟨a,ha⟩)

def forward (a b : Axis) : Prop :=
  (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 0)

instance (a b : Axis) : Decidable (forward a b) := by unfold forward; infer_instance

def rolls (a b c d : Axis) : Prop :=
  (avoid 0 a b ↔ avoid 1 c d) ∧ (avoid 1 a b ↔ avoid 2 c d) ∧ (avoid 2 a b ↔ avoid 0 c d)

instance (a b c d : Axis) : Decidable (rolls a b c d) := by unfold rolls; infer_instance

private theorem cyclic_step {a b c : ℝ} (hu : 0 < U) (hv : 0 < V)
    (e : a*U+b*V = 1) (f : b*U+c*V = 1) (g : c*U+a*V = 1) : a ≤ b := by
  by_contra! ha
  have hb : b < c := by
    apply lt_of_mul_lt_mul_right _ hv.le
    linarith [mul_lt_mul_of_pos_right ha hu]
  have hc : a < c := by
    apply lt_of_mul_lt_mul_right _ hv.le
    linarith [mul_lt_mul_of_pos_right ha hu,mul_lt_mul_of_pos_right hb hu]
  linarith [mul_lt_mul_of_pos_right hc hu,mul_lt_mul_of_pos_right ha hv]

private theorem cyclic (hp : p.Prime) (h : 3 < p) (hu : 0 < U) (hv : 0 < V)
    {a b c : ℕ} (sum : a+b+c = p)
    (e : a*U+b*V = 1) (f : b*U+c*V = 1) (g : c*U+a*V = 1) : False := by
  have h1 : a ≤ b := by exact_mod_cast cyclic_step hu hv e f g
  have h2 : b ≤ c := by exact_mod_cast cyclic_step hu hv f g e
  have h3 : c ≤ a := by exact_mod_cast cyclic_step hu hv g e f
  exact three_ne hp h a (by omega)

namespace Layout

variable (A : Layout p) (hp : p.Prime) (h : 3 < p)

def Tests (p : ℕ) (A : Layout p) (U V : ℝ) :=
  ∀ F : Axis → Axis → Prop, Good p (A.N F 0 * U + A.N F 1 * V)

variable (unit : ∀ i, A.E 0 i*U + A.E 1 i*V = 1) (tests : Tests p A U V)

include hp h unit tests in
theorem constant (F : Axis → Axis → Prop)
    (e : ∀ a, F (A.u a 0) (A.v a 0) ↔ F (A.u a 1) (A.v a 1)) :
    (∀ a, F (A.u a 0) (A.v a 0)) ∨ (∀ a, ¬F (A.u a 0) (A.v a 0)) := by
  have eq : A.N F 1 = A.N F 0 := congrArg count (funext fun a => propext (e a).symm)
  have he := tests F
  rw [eq,← mul_add] at he
  exact count_constant (he.count_dvd hp h (A.law hp h unit).total)

include unit in
theorem not_fixed (i : Axis)
    (e : ∀ a l, A.u a l = i ∨ A.v a l = i) : False := by
  have ez (l) : A.E l i = 0 := by
    apply Nat.eq_zero_of_not_pos
    intro h
    unfold E N at h
    obtain ⟨a,ha⟩ := count_pos.mp h
    exact (e a l).elim ha.1 ha.2
  simpa [ez] using unit i

include hp h unit tests in
private theorem no_same (a : Fin p) :
    A.u a 0 ≠ A.u a 1 ∧ A.v a 0 ≠ A.v a 1 := by
  constructor
  · intro ha
    have he (b) : A.u b 0 = A.u b 1 := by
      obtain ⟨f,hf⟩ := A.moves a b
      rw [(hf 0).1,(hf 1).1,ha]
    have e := A.constant hp h unit tests (fun x _ => x = A.u a 0)
      (fun b => by rw [he b])
    have h0 := e.resolve_right (fun h => h a rfl)
    apply A.not_fixed unit (A.u a 0)
    intro b l
    left
    rcases (show l = 0 ∨ l = 1 from (show ∀ l : Fin 2, l = 0 ∨ l = 1 by decide) l) with rfl|rfl
    · exact h0 b
    · exact (he b).symm.trans (h0 b)
  · intro ha
    have he (b) : A.v b 0 = A.v b 1 := by
      obtain ⟨f,hf⟩ := A.moves a b
      rw [(hf 0).2,(hf 1).2,ha]
    have e := A.constant hp h unit tests (fun _ y => y = A.v a 0)
      (fun b => by rw [he b])
    have h0 := e.resolve_right (fun h => h a rfl)
    apply A.not_fixed unit (A.v a 0)
    intro b l
    right
    rcases (show l = 0 ∨ l = 1 from (show ∀ l : Fin 2, l = 0 ∨ l = 1 by decide) l) with rfl|rfl
    · exact h0 b
    · exact (he b).symm.trans (h0 b)

def Shift (A : Layout p) (l r : Fin 2) :=
  ∀ a, rolls (A.u a l) (A.v a l) (A.u a r) (A.v a r)

include hp h unit tests in
private theorem rotation : A.Shift 0 1 ∨ A.Shift 1 0 := by
  have shape (a) :
      ((A.v a 0 = A.u a 1 ∧ A.u a 0 ≠ A.v a 1) ∨
        (A.v a 1 = A.u a 0 ∧ A.u a 1 ≠ A.v a 0)) ∧
      (forward (A.u a 0) (A.v a 0) ↔ forward (A.u a 1) (A.v a 1)) := by
    exact (show ∀ u v w z : Axis, u ≠ v → w ≠ z → (u ≠ w ∧ v ≠ z) →
      (∀ i, ¬ (avoid i u v ∧ avoid i w z)) →
      ((v = w ∧ u ≠ z) ∨ (z = u ∧ w ≠ v)) ∧ (forward u v ↔ forward w z) by decide)
      _ _ _ _ (A.dif a 0) (A.dif a 1) (A.no_same hp h unit tests a) (A.separate hp h unit a)
  have hf := A.constant hp h unit tests forward fun a => (shape a).2
  let o : Fin p := ⟨0,hp.pos⟩
  have hs : (∀ a, A.v a 0 = A.u a 1) ∨ (∀ a, A.v a 1 = A.u a 0) := by
    rcases (shape o).1 with h₁|h₂
    · left
      intro a
      obtain ⟨f,hf⟩ := A.moves o a
      rw [(hf 0).2,(hf 1).1,h₁.1]
    · right
      intro a
      obtain ⟨f,hf⟩ := A.moves o a
      rw [(hf 1).2,(hf 0).1,h₂.1]
  have e₁ : ∀ u v w z : Axis, u ≠ v → w ≠ z → v = w →
      forward u v → forward w z → rolls u v w z := by decide
  have e₂ : ∀ u v w z : Axis, u ≠ v → w ≠ z → v = w →
      ¬ forward u v → ¬ forward w z → rolls w z u v := by decide
  rcases hs with ha|ha <;> rcases hf with hf|hf
  · exact Or.inl fun a => e₁ _ _ _ _ (A.dif a 0) (A.dif a 1) (ha a) (hf a)
      ((shape a).2.mp (hf a))
  · exact Or.inr fun a => e₂ _ _ _ _ (A.dif a 0) (A.dif a 1) (ha a) (hf a)
      (mt (shape a).2.mpr (hf a))
  · exact Or.inr fun a => e₁ _ _ _ _ (A.dif a 1) (A.dif a 0) (ha a)
      ((shape a).2.mp (hf a)) (hf a)
  · exact Or.inl fun a => e₂ _ _ _ _ (A.dif a 1) (A.dif a 0) (ha a)
      (mt (shape a).2.mpr (hf a)) (hf a)

include hp h in
private theorem impossible_shift {l r : Fin 2} (e : A.Shift l r)
    (hu : 0 < U) (hv : 0 < V) (one : ∀ i, A.E l i * U + A.E r i * V = 1) : False := by
  have h0 : A.E l 0 = A.E r 1 := congrArg count (funext fun a => propext (e a).1)
  have h1 : A.E l 1 = A.E r 2 := congrArg count (funext fun a => propext (e a).2.1)
  have h2 : A.E l 2 = A.E r 0 := congrArg count (funext fun a => propext (e a).2.2)
  have he := A.sum r
  rw [Fin.sum_univ_three] at he
  apply cyclic hp h hv hu he
  · rw [← h0,add_comm]; exact one _
  · rw [← h1,add_comm]; exact one _
  · rw [← h2,add_comm]; exact one _

include hp h unit tests in
theorem impossible (hu : 0 < U) (hv : 0 < V) : False := by
  rcases A.rotation hp h unit tests with e|e
  · exact A.impossible_shift hp h e hu hv unit
  · exact A.impossible_shift hp h e hv hu (fun i => by rw [add_comm]; exact unit i)

end Layout
end Poly.HexPair
