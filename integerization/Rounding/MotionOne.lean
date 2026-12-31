module

public import Rounding.Chamber

@[expose] public section

/-! Separating an affine map from the identity by finitely many strict
affine comparisons on a bounded set. A finite-order map is handled by
signs along the cycle, including points arbitrarily near its fixed set.
A map without fixed points admits a finite open cover by separators. -/

noncomputable section
namespace Rounding.Motion
open scoped Classical
open Set

abbrev Form := ℂ →ᵃ[ℝ] ℝ

def TranslationPower (h : ℂ →ᵃ[ℝ] ℂ) : Prop :=
  ∃ m : ℕ, 0 < m ∧ ∃ v : ℂ, ∀ x, (h : ℂ → ℂ)^[m] x = x + v

variable {S : Set ℂ} {h : ℂ →ᵃ[ℝ] ℂ}

/-- Equal truth values on the displayed list force a fixed point. -/
def Separates (h : ℂ →ᵃ[ℝ] ℂ) (S : Set ℂ) (U : Set Form) : Prop :=
  ∀ x ∈ S, (∀ l ∈ U, 0 < l x ↔ 0 < l (h x)) → x = h x

private theorem cycle {m : ℕ} (hm : 0 < m) (u : ℕ → ℝ) (hu : u m = u 0)
    (he : ∀ k < m, u k < u (k+1) ↔ u (k+1) < u (k+2)) : u 0 = u 1 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  have hi (k : ℕ) (hk : k ≤ n) : u 0 < u 1 ↔ u k < u (k+1) := by
    induction k with
    | zero => exact Iff.rfl
    | succ k ih => exact (ih (by omega)).trans (he k (by omega))
  have hn : ¬ u 0 < u 1 := by
    intro h
    have ht (k : ℕ) (hk : k ≤ n) : u 0 < u (k+1) := by
      induction k with
      | zero => exact h
      | succ k ih => exact (ih (by omega)).trans ((hi _ hk).mp h)
    exact (ht n le_rfl).ne hu.symm
  have hd (k : ℕ) (hk : k ≤ n) : u (k+1) ≤ u 1 := by
    induction k with
    | zero => exact le_rfl
    | succ k ih => exact (not_lt.mp (mt (hi _ hk).mpr hn)).trans (ih (by omega))
  exact le_antisymm (hu ▸ hd n le_rfl) (not_lt.mp hn)

private def pull (h : ℂ →ᵃ[ℝ] ℂ) (l : Form) : ℕ → Form
  | 0 => l
  | k+1 => (pull h l k).comp h

private theorem pull_apply (h : ℂ →ᵃ[ℝ] ℂ) (l : Form) (k : ℕ) (x : ℂ) :
    pull h l k x = l ((h : ℂ → ℂ)^[k] x) := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih => rw [pull, AffineMap.comp_apply, ih, Function.iterate_succ_apply]

private def jump (h : ℂ →ᵃ[ℝ] ℂ) (l : Form) (k : ℕ) : Form :=
  pull h l (k+1) - pull h l k

private theorem periodic_coordinate {m : ℕ} (hm : 0 < m)
    (hper : ∀ x, (h : ℂ → ℂ)^[m] x = x) (l : Form) (x : ℂ)
    (ht : ∀ k < m, 0 < jump h l k x ↔ 0 < jump h l k (h x)) : l x = l (h x) := by
  refine cycle hm (fun k => pull h l k x) ?_ ?_
  · rw [pull_apply, hper]
    rfl
  intro k hk
  have hj : 0 < pull h l (k+1) x - pull h l k x ↔
      0 < pull h l (k+2) x - pull h l (k+1) x := ht k hk
  rwa [sub_pos, sub_pos] at hj

theorem periodic {m : ℕ} (hm : 0 < m) (hper : ∀ x, (h : ℂ → ℂ)^[m] x = x) :
    ∃ U : Set Form, U.Finite ∧ Separates h S U := by
  let r : Form := Complex.reLm.toAffineMap
  let s : Form := Complex.imLm.toAffineMap
  let U := ⋃ k : Fin m, ({jump h r k.val, jump h s k.val} : Set Form)
  have hu : U.Finite := Set.finite_iUnion fun _ => (Set.finite_singleton _).insert _
  refine ⟨U, hu, ?_⟩
  intro x _ ht
  apply Complex.ext
  · exact periodic_coordinate hm hper r x fun k hk =>
      ht _ (Set.mem_iUnion.mpr ⟨⟨k,hk⟩, .inl rfl⟩)
  · exact periodic_coordinate hm hper s x fun k hk =>
      ht _ (Set.mem_iUnion.mpr ⟨⟨k,hk⟩, .inr rfl⟩)

private theorem separate_real (l : Form) {x y : ℂ} (hne : l x ≠ l y) :
    ∃ f : Form, 0 < f x ∧ f y < 0 := by
  rcases lt_or_gt_of_ne hne with h | h
  · obtain ⟨r, hx, hy⟩ := exists_between h
    exact ⟨AffineMap.const ℝ ℂ r - l, sub_pos.mpr hx, sub_neg.mpr hy⟩
  · obtain ⟨r, hy, hx⟩ := exists_between h
    exact ⟨l - AffineMap.const ℝ ℂ r, sub_pos.mpr hx, sub_neg.mpr hy⟩

private theorem separate_pair {x y : ℂ} (hne : x ≠ y) :
    ∃ f : Form, 0 < f x ∧ f y < 0 := by
  by_cases hr : x.re = y.re
  · exact separate_real Complex.imLm.toAffineMap (x := x) (y := y)
      (fun hi => hne (Complex.ext hr hi))
  exact separate_real Complex.reLm.toAffineMap (x := x) (y := y) hr

theorem no_fixed (hb : Bornology.IsBounded S) (hne : ∀ x ∈ closure S, x ≠ h x) :
    ∃ U : Set Form, U.Finite ∧ Separates h S U := by
  let O (f : Form) := {x | 0 < f x} ∩ {x | f (h x) < 0}
  have ho (f : Form) : IsOpen (O f) :=
    (isOpen_lt continuous_const f.continuous_of_finiteDimensional).inter
      (isOpen_lt (f.continuous_of_finiteDimensional.comp h.continuous_of_finiteDimensional)
        continuous_const)
  have hc : IsCompact (closure S) :=
    Metric.isCompact_iff_isClosed_bounded.mpr ⟨isClosed_closure, hb.closure⟩
  have hcov : closure S ⊆ ⋃ f, O f :=
    fun x hx => Set.mem_iUnion.mpr (separate_pair (hne x hx))
  obtain ⟨u, hu⟩ := hc.elim_finite_subcover O ho hcov
  refine ⟨u, u.finite_toSet, ?_⟩
  intro x hx ht
  obtain ⟨f, hf, hpos, hneg⟩ := Set.mem_iUnion₂.mp (hu (subset_closure hx))
  exact False.elim (hneg.not_ge ((ht f hf).mp hpos).le)

theorem TranslationPower.separates (hp : TranslationPower h) (hb : Bornology.IsBounded S) :
    ∃ U : Set Form, U.Finite ∧ Separates h S U := by
  obtain ⟨m, hm, v, hv⟩ := hp
  by_cases hzero : v = 0
  · exact periodic hm (fun x => (hv x).trans (by rw [hzero, add_zero]))
  apply no_fixed hb
  intro x _ hx
  have heq := (hv x).symm.trans (Function.iterate_fixed hx.symm m)
  exact hzero (add_left_cancel (heq.trans (add_zero x).symm))

end Rounding.Motion
