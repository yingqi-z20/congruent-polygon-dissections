module

public import Poly.SectorCode

@[expose] public section

/-! Basic properties of the finite lists. A state used by a real
table can be selected periodically in the angular variable. -/
noncomputable section
namespace Poly.Lift.Restrict
open scoped Classical

variable {K : Kind} {U : State} {a : Actor} {w u : ℝ} {d : ℕ} {S : Table}

private def IndexOk (K : Kind) (a : Actor) : Bool :=
  decide (a.2.1 = 0 ∨ a.2.1 = K.w ∨ a.2.1 = K.w-1 ∨ (K = .E ∧ a.2.1 = 1))

private theorem index_all (K : Kind) :
    (states K).all (fun U => U.all (IndexOk K)) = true := by
  cases K <;> decide

theorem shift_index (hU : U ∈ states K) (ha : a ∈ U) :
    a.2.1 = 0 ∨ a.2.1 = K.w ∨ a.2.1 = K.w-1 ∨ (K = .E ∧ a.2.1 = 1) := by
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp (index_all K) U hU) a ha)

private theorem nodup_all (K : Kind) :
    (states K).all (fun U => decide U.Nodup) = true := by
  cases K <;> decide

theorem states_nodup (hU : U ∈ states K) : U.Nodup :=
  of_decide_eq_true (List.all_eq_true.mp (nodup_all K) U hU)

theorem Scale.strict (h : Scale K w u) : StrictMono (coord K w u) := by
  intro i j hij
  have h₀ : (i:ℝ) < j := by exact_mod_cast hij
  have h₁ : (((i+2)/5 : ℕ) : ℝ) ≤ (((j+2)/5 : ℕ) : ℝ) := by
    exact_mod_cast (show (i+2)/5 ≤ (j+2)/5 by omega)
  exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_right h₀ h.pos)
    (mul_le_mul_of_nonneg_right h₁ (sub_nonneg.mpr h.lower))

theorem Scale.injective (h : Scale K w u) : Function.Injective (inflate K w u) := by
  rintro ⟨a,i,f⟩ ⟨b,j,g⟩ he
  simpa only [inflate,Prod.mk.injEq,h.strict.injective.eq_iff] using he

theorem Scale.nodup (h : Scale K w u) (hU : U ∈ states K) :
    (U.map (inflate K w u)).Nodup :=
  (states_nodup hU).map h.injective

theorem Pattern.periodic (h : Pattern S d K u)
    (hp : ∀ j, S.ray (j+2*d) = S.ray j) :
    ∃ D : Field, (∀ j, D j ∈ states K) ∧
      (∀ j, S.state d j = decode K S.w u (D j)) ∧
      (∀ j, D (j+2*d) = D j) := by
  choose U hu he using h.2
  refine ⟨fun j => U (j % (2*d)),fun j => hu _,?_,fun j => by simp⟩
  intro j
  have ha (n : ℕ) : S.state d (j % (2*d) + 2*d*n) = S.state d (j % (2*d)) := by
    induction n with
    | zero => simp
    | succ n ih => rw [Nat.mul_succ,← add_assoc,state_period hp,ih]
  rw [← he,← ha (j / (2*d)),Nat.mod_add_div]

end Poly.Lift.Restrict
