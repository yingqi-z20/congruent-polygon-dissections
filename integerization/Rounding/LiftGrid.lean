module

public import Rounding.Basic

@[expose] public section

/-! A fixed short coordinate path, expressed as signed multiplicities on
positively oriented unit edges. Testing against arbitrary potentials gives
both the endpoint formula for its lifts and every coordinate displacement. -/

noncomputable section
namespace Rounding.LiftGrid

open scoped Classical

variable {d B : ℕ}

private def length (z : Grid d) : ℕ := ∑ i, (z i).natAbs

private theorem length_le {z : Grid d} (hz : z ∈ box 0 B) : length z ≤ B * d := by
  have h (i : Fin d) (_ : i ∈ Finset.univ) : (z i).natAbs ≤ B := by
    have hi := mem_box.mp hz i
    rw [Pi.zero_apply, sub_zero] at hi
    exact Int.ofNat_le.mp ((Int.natCast_natAbs _).le.trans hi)
  simpa [length, mul_comm] using
    (Finset.sum_le_card_nsmul Finset.univ (fun i => (z i).natAbs) B h)

private theorem shorter {z y : Grid d} (hz : z ∈ box 0 B) (j : Fin d)
    (hj : (y j).natAbs + 1 = (z j).natAbs) (he : ∀ i ≠ j, y i = z i) :
    y ∈ box 0 B ∧ length y + 1 = length z := by
  constructor
  · apply mem_box.mpr
    intro i
    have hi := mem_box.mp hz i
    by_cases h : i = j
    · subst i
      rw [Pi.zero_apply, sub_zero, ← Int.natCast_natAbs] at hi ⊢
      omega
    · rw [he i h]
      exact hi
  · unfold length
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j),
      ← Finset.sum_erase_add Finset.univ (fun i => (z i).natAbs) (Finset.mem_univ j),
      add_assoc, hj]
    apply congrArg (· + (z j).natAbs)
    exact Finset.sum_congr rfl fun i hi => congrArg Int.natAbs (he i (Finset.mem_erase.mp hi).1)

private theorem peel {z : Grid d} (hz : z ∈ box 0 B) (hne : z ≠ 0) :
    ∃ y ∈ box (0 : Grid d) B, ∃ x ∈ box (0 : Grid d) B, ∃ (j : Fin d) (σ : ℝ),
      length y + 1 = length z ∧ |σ| = 1 ∧
      ∀ p : Grid d → ℝ, p z - p y = σ * (p (x + Pi.single j 1) - p x) := by
  obtain ⟨j, hj⟩ : ∃ j, z j ≠ 0 := by
    by_contra! h
    exact hne (funext h)
  rcases lt_or_gt_of_ne hj with hj | hj
  · let y : Grid d := z + Pi.single j 1
    have hy : y ∈ box 0 B ∧ length y + 1 = length z := by
      apply shorter hz j
      · unfold y
        rw [Pi.add_apply, Pi.single_eq_same]
        omega
      · intro i hi
        simp [y, Pi.single_eq_of_ne hi]
    refine ⟨y, hy.1, z, hz, j, -1, hy.2, by simp, ?_⟩
    intro p
    simp [y]
  · let y : Grid d := z - Pi.single j 1
    have hy : y ∈ box 0 B ∧ length y + 1 = length z := by
      apply shorter hz j
      · unfold y
        rw [Pi.sub_apply, Pi.single_eq_same]
        omega
      · intro i hi
        simp [y, Pi.single_eq_of_ne hi]
    refine ⟨y, hy.1, y, hy.1, j, 1, hy.2, abs_one, ?_⟩
    intro p
    simp [y]

private def delta (x : Grid d) (k : Fin d) (σ : ℝ) (u : Grid d) (j : Fin d) : ℝ :=
  if u = x then if j = k then σ else 0 else 0

private theorem delta_sum {x : Grid d} (hx : x ∈ box 0 B) (k : Fin d) (σ : ℝ)
    (q : Grid d → Fin d → ℝ → ℝ) (h0 : ∀ u j, q u j 0 = 0) :
    ∑ u ∈ box 0 B, ∑ j, q u j (delta x k σ u j) = q x k σ := by
  rw [Finset.sum_eq_single_of_mem x hx]
  · rw [Finset.sum_eq_single k]
    · simp [delta]
    · intro j _ hj
      simp [delta, hj, h0]
    · simp
  · intro u _ hu
    simp [delta, hu, h0]

private theorem construct {z : Grid d} (hz : z ∈ box 0 B) :
    ∃ U : Grid d → Fin d → ℝ, (∑ u ∈ box 0 B, ∑ j, |U u j|) ≤ (length z : ℝ) ∧
      ∀ p : Grid d → ℝ, (∑ u ∈ box 0 B, ∑ j, U u j * (p (u + Pi.single j 1) - p u)) =
        p z - p 0 := by
  by_cases hne : z = 0
  · subst z
    exact ⟨fun _ _ => 0, by simp, by simp⟩
  obtain ⟨y, hy, x, hx, k, σ, hl, hσ, hstep⟩ := peel hz hne
  obtain ⟨U, hu, hp⟩ := construct hy
  refine ⟨fun u j => U u j + delta x k σ u j, ?_, ?_⟩
  · calc
      _ ≤ ∑ u ∈ box 0 B, ∑ j, (|U u j| + |delta x k σ u j|) :=
        Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => abs_add_le _ _
      _ = (∑ u ∈ box 0 B, ∑ j, |U u j|) + |σ| := by
        simp only [Finset.sum_add_distrib]
        rw [delta_sum hx k σ (fun _ _ t => |t|) (by simp)]
      _ ≤ (length z : ℝ) := by
        rw [hσ, ← hl, Nat.cast_add, Nat.cast_one]
        exact add_le_add_left hu _
  · intro p
    simp only [add_mul, Finset.sum_add_distrib, hp]
    rw [Finset.sum_eq_single_of_mem x hx]
    · rw [Finset.sum_eq_single k]
      · simp only [delta, ↓reduceIte, ← hstep]
        ring
      · intro j _ hj
        simp [delta, hj]
      · simp
    · intro u _ hu'
      simp [delta, hu']
termination_by length z
decreasing_by omega

/-- A path of total absolute multiplicity at most B*d. Its signed count
in each direction is exactly the required displacement. -/
theorem path {z : Grid d} (hz : z ∈ box 0 B) :
    ∃ U : Grid d → Fin d → ℝ, (∀ u j, |U u j| ≤ (B : ℝ) * d) ∧
      (∑ u ∈ box 0 B, ∑ j, |U u j|) ≤ (B : ℝ) * d ∧
      (∀ j, ∑ u ∈ box 0 B, U u j = (z j : ℝ)) ∧
      ∀ p : Grid d → ℝ, (∑ u ∈ box 0 B, ∑ j, U u j * (p (u + Pi.single j 1) - p u)) =
        p z - p 0 := by
  obtain ⟨U, hu, hp⟩ := construct hz
  have hb : (∑ u ∈ box 0 B, ∑ j, |U u j|) ≤ (B : ℝ) * d :=
    hu.trans (by exact_mod_cast length_le hz)
  let W (u : Grid d) (j : Fin d) := if u ∈ box 0 B then U u j else 0
  have he (u : Grid d) (hu' : u ∈ box 0 B) : W u = U u := by
    funext j
    exact ite_eq_left hu'
  refine ⟨W, ?_, ?_, ?_, ?_⟩
  · intro u j
    by_cases hu' : u ∈ box 0 B
    · rw [he u hu']
      refine le_trans ?_ hb
      exact le_trans
        (Finset.single_le_sum (f := fun k => |U u k|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j))
        (Finset.single_le_sum (f := fun x => ∑ k, |U x k|)
          (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) hu')
    · rw [show W u j = 0 from ite_eq_right hu', abs_zero]
      positivity
  · refine le_of_eq_of_le ?_ hb
    exact Finset.sum_congr rfl fun u hu' => by rw [he u hu']
  · intro j
    have h := hp (fun x => (x j : ℝ))
    simp only [Pi.zero_apply, Int.cast_zero, sub_zero] at h
    refine Eq.trans ?_ h
    apply Finset.sum_congr rfl
    intro u hu'
    rw [he u hu', Finset.sum_eq_single j]
    · simp
    · intro i _ hi
      simp [Pi.single_eq_of_ne (Ne.symm hi)]
    · simp
  · intro p
    refine Eq.trans ?_ (hp p)
    exact Finset.sum_congr rfl fun u hu' => by rw [he u hu']

end Rounding.LiftGrid
