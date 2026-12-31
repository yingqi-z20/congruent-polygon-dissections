module

public import Rounding.Transit
public import Rounding.EnergyBasic

@[expose] public section

/-! Window intervals and the data passed from feasibility to the
measurement optimization in §§2–4 of `families/整数化.md`. -/

noncomputable section
namespace Rounding.Graph
open scoped Classical
variable {V E : Type} {d : ℕ} (G : Graph V E)

def lower (a : Finset E) (f : E → ℝ) (e : E) : ℝ := if e ∈ a then 0 else min 0 (f e)
def upper (a : Finset E) (f : E → ℝ) (e : E) : ℝ := if e ∈ a then 1 else max 1 (f e)

structure Prepared (s a : Finset E) (π : V → Grid d) (f g y g₀ : E → ℝ)
    (R B : ℕ) (M ε η : ℝ) : Prop where
  subset : a ⊆ s
  pos : 0 < ε
  lo : IsIntOn s (lower a f)
  hi : IsIntOn s (upper a f)
  feasible : ∃ F, G.Legal s f (lower a f) (upper a f) F
  packed : G.Packed s π R M (y-f)
  onTight : ∀ e ∈ a, y e = g e
  bal : G.Bal s (g₀-f)
  box : ∀ e ∈ s, lower a f e ≤ g₀ e ∧ g₀ e ≤ upper a f e
  close : ∀ e ∈ s, |g₀ e - y e| ≤ η
  margin : ∀ e ∈ a, ε/2 ≤ g₀ e ∧ g₀ e ≤ 1-ε/2
  outside : ∀ e ∉ s, y e = f e ∧ g₀ e = f e
  Bpos : 1 ≤ B
  fbound : ∀ e ∈ s, |f e| ≤ (B:ℝ)
  gbound : ∀ e ∈ s, |g₀ e| ≤ (B:ℝ)
  diff : ∀ e ∈ s, |g₀ e-f e| ≤ 2*(B:ℝ)

structure Controlled (s a : Finset E) (q : Finset V) (f g₀ F : E → ℝ)
    (B : ℕ) (D : ℝ) : Prop where
  integral : IsIntOn s F
  tight : ∀ e ∈ a, F e = 0 ∨ F e = 1
  keep : ∀ e ∈ s, 0 ≤ f e → f e ≤ 1 → F e = 0 ∨ F e = 1
  bound : ∀ e ∈ s, |F e| ≤ (B:ℝ)
  shift : ∀ e ∈ s, |(F-f) e| ≤ 2*(B:ℝ)
  residual : ∀ e ∈ s, |(F-g₀) e| ≤ 2*(B:ℝ)
  mass : ∑ e ∈ s, |(F-g₀) e| ≤ (s.card : ℝ) * (2*(B:ℝ))
  path : ∀ x ∈ q, ∀ y ∈ q, ∃ p : List E,
    (G.orient (F-g₀)).Walk (s.filter fun e => (F-g₀) e ≠ 0) x y p ∧
      (G.count q p : ℝ) ≤ D

variable {s a : Finset E} {f : E → ℝ} {B : ℕ}

theorem lower_int (a : Finset E) (hf : IsIntOn s f) : IsIntOn s (lower a f) := by
  intro e he
  obtain ⟨k,hk⟩ := hf e he
  by_cases h : e ∈ a
  · exact ⟨0,by simp [lower,h]⟩
  exact ⟨min 0 k,by rw [lower,ite_eq_right h,hk,Int.cast_min,Int.cast_zero]⟩

theorem upper_int (a : Finset E) (hf : IsIntOn s f) : IsIntOn s (upper a f) := by
  intro e he
  obtain ⟨k,hk⟩ := hf e he
  by_cases h : e ∈ a
  · exact ⟨1,by simp [upper,h]⟩
  exact ⟨max 1 k,by rw [upper,ite_eq_right h,hk,Int.cast_max,Int.cast_one]⟩

theorem lower_upper (a : Finset E) (f : E → ℝ) (e : E) : lower a f e ≤ upper a f e := by
  unfold lower upper
  split
  · exact zero_le_one
  exact le_trans (min_le_right _ _) (le_max_right _ _)

theorem interval_abs {x : ℝ} {e : E} (hB : 1 ≤ B) (hf : |f e| ≤ (B:ℝ))
    (hx : lower a f e ≤ x ∧ x ≤ upper a f e) : |x| ≤ (B:ℝ) := by
  have hb : (1:ℝ) ≤ B := by exact_mod_cast hB
  have h₀ : -(B:ℝ) ≤ 0 := neg_nonpos.mpr (Nat.cast_nonneg _)
  rw [abs_le] at hf ⊢
  unfold lower upper at hx
  split at hx
  · exact ⟨h₀.trans hx.1,hx.2.trans hb⟩
  · exact ⟨(le_min h₀ hf.1).trans hx.1,hx.2.trans (max_le hb hf.2)⟩

theorem pair_abs {x y b : ℝ} (hx : |x| ≤ b) (hy : |y| ≤ b) :
    |x-y| ≤ 2*b := (abs_sub _ _).trans ((add_le_add hx hy).trans_eq (two_mul _).symm)

theorem integral_bit {x : ℝ} (hx : ∃ k : ℤ, x = k) (hl : 0 ≤ x) (hh : x ≤ 1) :
    x = 0 ∨ x = 1 := by
  obtain ⟨k,rfl⟩ := hx
  have hlo : 0 ≤ k := by exact_mod_cast hl
  have hhi : k ≤ 1 := by exact_mod_cast hh
  rcases (show k = 0 ∨ k = 1 by omega) with h|h <;> simp [h]

end Rounding.Graph
