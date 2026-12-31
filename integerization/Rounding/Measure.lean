module

public import Rounding.MeasureEstimate
public import Rounding.Energy

/-! Finite-window energy applied to moving displacement measurements.
The final bound restores the contributions of all edges outside the core. -/

@[expose] public section
noncomputable section
namespace Rounding.Graph
open scoped Classical


variable {V E : Type} {d : ℕ} (G : Graph V E)

theorem measure_energy {s : Finset E} {f lo hi F g₀ : E → ℝ} {π : V → Grid d}
    {q : Finset V} {r B N ℓ : ℕ} {D M L : ℝ}
    (hl : IsIntOn s lo) (hh : IsIntOn s hi)
    (hmin : G.Minimizes s f lo hi (G.measure q π r) (tests d N r) F)
    (hbal : G.Bal s (g₀-f)) (hg : ∀ e ∈ s, lo e ≤ g₀ e ∧ g₀ e ≤ hi e)
    (hB : ∀ e ∈ s, π (G.dst e) ∈ box (π (G.src e)) B)
    (hf : ∀ x : Grid d, (s.filter (fun e => π (G.src e) = x)).card ≤ B^2)
    (hz : ∀ e ∈ s, |(F-f) e| ≤ 2*(B : ℝ))
    (hpath : ∀ x ∈ q, ∀ y ∈ q, ∃ p : List E,
      (G.orient (F-g₀)).Walk (s.filter fun e => (F-g₀) e ≠ 0) x y p ∧ (G.count q p : ℝ) ≤ D)
    (hmass : ∑ e ∈ s, |(F-g₀) e| ≤ M)
    (herr : ∑ i ∈ tests d N r, |H s (G.measure q π r) i (g₀-f)| ≤ L)
    (hD : 0 ≤ D) (hℓ : 0 < ℓ) (hDℓ : D ≤ ℓ) :
    let C := (vol d r : ℝ) * d * B
    let P := (vol d r : ℝ) * (B : ℝ)^2 * (2*B) * B
    energy s (G.measure q π r) (tests d N r) (F-f) ≤
      C * M * (2 * B * ℓ + P * D / ℓ) + P * L := by
  let C := (vol d r : ℝ) * d * B
  let P := (vol d r : ℝ) * (B : ℝ)^2 * (2*B) * B
  have hH (i) (_ : i ∈ tests d N r) : |H s (G.measure q π r) i (F-f)| ≤ P :=
    G.measure_H q r hB hf hz i
  have hP : 0 ≤ P := by unfold P; positivity
  apply energy_of_error hP hH _ herr
  exact G.energy_cost (C := C) (J := B) hl hh hmin hbal hg
    (fun e he => G.measure_sum_abs q π _ r B e (hB e he))
    (fun i _ e he => G.measure_abs q π r B e (hB e he) i)
    (fun e _ hn _ _ => by simp [measure,hn])
    hH hpath hmass (by unfold C; positivity) (by positivity) hP hD hℓ hDℓ


theorem measure_moment {s : Finset E} {z : E → ℝ} {π : V → Grid d}
    {q : Finset V} {r B N : ℕ} {a : ℝ} (ha : 0 ≤ a)
    (hB : ∀ e ∈ s, π (G.dst e) ∈ box (π (G.src e)) B)
    (hsrc : ∀ e ∈ s, π (G.src e) ∈ box (0 : Grid d) N)
    (hz : ∀ e ∈ s, |z e| ≤ 2*(B : ℝ))
    (henergy : energy s (G.measure q π r) (tests d N r) z ≤ a^2 * (vol d r : ℝ)^3)
    (x : Grid d) (j : Fin d) :
    |∑ v ∈ box (0 : Grid d) r, G.moment s π r z (x+v) j| ≤
      a * (vol d r : ℝ)^2 + (vol d r : ℝ) *
        (s.filter fun e => ¬G.inner q e).card * (2*B) * B := by
  let U := box (0 : Grid d) r
  let m (v : Grid d) := H s (G.measure q π r) (x+v,j) z
  let t := s.filter fun e => ¬G.inner q e
  have card : U.card = vol d r := card_box ..
  have h₁ : |∑ v ∈ U, m v| ≤ a * (vol d r : ℝ)^2 := by
    have inj : Set.InjOn (fun v => (x+v,j)) (↑U) := by
      intro v _ w _ h
      exact add_left_cancel (congrArg Prod.fst h)
    have hs := sum_sq_le_energy U (fun v => (x+v,j)) inj (G.measure_outside q r z hsrc)
    apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
    rw [card] at hs
    apply hs.trans
    exact (mul_le_mul_of_nonneg_left henergy (by positivity : 0 ≤ (vol d r : ℝ))).trans_eq
      (by ring)
  let w (v : Grid d) := G.moment s π r z (x+v) j
  have h₂ : |∑ v ∈ U, (w v - m v)| ≤
      (vol d r : ℝ) * t.card * (2*B) * B := by
    apply (Finset.abs_sum_le_sum_abs ..).trans
    rw [← card, mul_assoc, mul_assoc, ← nsmul_eq_mul]
    apply Finset.sum_le_card_nsmul
    intro v _
    have hsub : t ⊆ s := Finset.filter_subset _ _
    have he : w v - m v = H t (G.fullMeasure π r) (x+v,j) z :=
      G.moment_sub_measure s q π r z (x+v,j)
    rw [he, ← mul_assoc]
    exact abs_H (x+v,j) (by positivity) (fun e he => hz e (hsub he))
      (fun e he => G.fullMeasure_abs π r B e (hB e (hsub he)) _)
  rw [Finset.sum_sub_distrib] at h₂
  have hh := (abs_add_le _ _).trans (add_le_add h₁ h₂)
  rw [add_sub_cancel] at hh
  exact hh

end Rounding.Graph
