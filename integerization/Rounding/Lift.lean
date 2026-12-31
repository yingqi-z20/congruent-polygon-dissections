module

public import Rounding.LiftGrid
public import Rounding.Transit

@[expose] public section

/-! The same coordinate path is lifted at every translation. The only region
where a unit lift is required is the source window enlarged by 2r+B. -/

noncomputable section
namespace Rounding.Graph
open scoped Classical

variable {V E : Type} {d B N r : ℕ}

private theorem inside {x u t : Grid d} (hx : x ∈ box 0 N) (hu : u ∈ box 0 B)
    (ht : t ∈ box 0 (2*r)) : x + u + t ∈ box 0 (N+2*r+B) := by
  apply mem_box.mpr
  intro i
  have h1 := mem_box.mp hx i
  have h2 := mem_box.mp hu i
  have h3 := mem_box.mp ht i
  simp only [Pi.zero_apply, sub_zero, Pi.add_apply, abs_le] at h1 h2 h3 ⊢
  omega

private theorem nearby {x y u t : Grid d} (hu : u ∈ box 0 B)
    (hy : y ∈ box (x+u+t) (B^2)) : y ∈ box (x+t) (liftBound B d) := by
  apply mem_box.mpr
  intro i
  have h1 := mem_box.mp hu i
  have h2 := mem_box.mp hy i
  have h3 : B + B^2 ≤ liftBound B d := by unfold liftBound; omega
  simp only [Pi.zero_apply, sub_zero, Pi.add_apply, abs_le] at h1 h2 ⊢
  omega

private theorem change_order (S : Finset E) (U : Grid d → Fin d → ℝ)
    (T : Grid d → Fin d → E → ℝ) (p : E → ℝ) (B : ℕ) :
    (∑ a ∈ S, (∑ u ∈ box 0 B, ∑ j, U u j * T u j a) * p a) =
    ∑ u ∈ box 0 B, ∑ j, U u j * ∑ a ∈ S, T u j a * p a := by
  simp only [Finset.sum_mul, Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

private theorem abs_bound (U T : Grid d → Fin d → ℝ)
    (hu : (∑ u ∈ box 0 B, ∑ j, |U u j|) ≤ (B : ℝ) * d)
    (ht : ∀ u ∈ box 0 B, ∀ j, |T u j| ≤ (B : ℝ)) :
    |∑ u ∈ box 0 B, ∑ j, U u j * T u j| ≤ (liftBound B d : ℝ) := by
  calc
    _ ≤ ∑ u ∈ box 0 B, |∑ j, U u j * T u j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ u ∈ box 0 B, ∑ j, |U u j| * B := by
      refine Finset.sum_le_sum fun u hum => (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine Finset.sum_le_sum fun j _ => ?_
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (ht u hum j) (abs_nonneg _)
    _ = (∑ u ∈ box 0 B, ∑ j, |U u j|) * B := by simp only [Finset.sum_mul]
    _ ≤ (B : ℝ) * d * B := mul_le_mul_of_nonneg_right hu (by positivity)
    _ ≤ _ := by exact_mod_cast (show B*d*B ≤ liftBound B d by unfold liftBound; omega)

variable (G : Graph V E)

/-- Lift every edge and all its translates. The projected displacement is
retained separately for use in the moment estimate. -/
theorem exists_lift (s S : Finset E) (π : V → Grid d) (rep : Grid d → V) (B N r : ℕ)
    (T : Grid d → Fin d → E → ℝ) (_hd : 2 ≤ d) (_hB : 1 ≤ B)
    (hsrc : ∀ e ∈ s, π (G.src e) ∈ box (0 : Grid d) N)
    (hspan : ∀ e ∈ s, π (G.dst e) ∈ box (π (G.src e)) B)
    (hT : ∀ x ∈ box (0 : Grid d) (N+2*r+B), ∀ j,
      G.Chain S (T x j) (rep x) (rep (x+unit j)) ∧ ∀ a ∈ S,
        |T x j a| ≤ (B : ℝ) ∧ (T x j a ≠ 0 → π (G.src a) ∈ box x (B^2))) :
    ∃ U : E → Grid d → Fin d → ℝ,
    (∀ e ∈ s, ∀ u ∈ box (0 : Grid d) B, ∀ j, |U e u j| ≤ (B : ℝ)*d) ∧
    (∀ e ∈ s, ∀ j, ∑ u ∈ box (0 : Grid d) B, U e u j =
      (π (G.dst e) j : ℝ) - (π (G.src e) j : ℝ)) ∧
    ∀ e ∈ s, ∀ t ∈ box (0 : Grid d) (2*r),
      G.Chain S (G.lifted π B U T e t) (rep (π (G.src e)+t)) (rep (π (G.dst e)+t)) ∧
      G.Near S π (π (G.src e)+t) (liftBound B d) (G.lifted π B U T e t) := by
  let D (e : E) : Grid d := if e ∈ s then π (G.dst e) - π (G.src e) else 0
  have hD (e : E) (he : e ∈ s) : D e = π (G.dst e) - π (G.src e) := ite_eq_left he
  have hb (e : E) : D e ∈ box 0 B := by
    by_cases he : e ∈ s
    · rw [hD e he]
      simpa using hspan e he
    · rw [show D e = 0 from ite_eq_right he]
      simp
  let U (e : E) := (LiftGrid.path (hb e)).choose
  have hU (e : E) := (LiftGrid.path (hb e)).choose_spec
  refine ⟨U, fun e _ u _ j => (hU e).1 u j, ?_, ?_⟩
  · intro e he j
    exact ((hU e).2.2.1 j).trans (by rw [hD e he, Pi.sub_apply, Int.cast_sub])
  · intro e he t ht
    have hv (u : Grid d) (hu : u ∈ box 0 B) := hT _ (inside (hsrc e he) hu ht)
    constructor
    · intro p
      let x := π (G.src e)
      let q (u : Grid d) := p (rep (x + u + t))
      have hp : (∑ u ∈ box 0 B, ∑ j, U e u j * (q (u + unit j) - q u)) =
          q (D e) - q 0 := (hU e).2.2.2 q
      have hq : q (D e) - q 0 = p (rep (π (G.dst e) + t)) - p (rep (π (G.src e) + t)) := by
        simp only [q, x, hD e he, add_sub_cancel, add_zero]
      refine Eq.trans (change_order S (U e) (fun u => T (x + u + t))
        (fun a => p (G.dst a) - p (G.src a)) B) (Eq.trans ?_ (hp.trans hq))
      apply Finset.sum_congr rfl
      intro u hu
      apply Finset.sum_congr rfl
      intro j _
      have hc := (hv u hu j).1 p
      unfold q x
      rw [hc, show π (G.src e) + u + t + unit j = π (G.src e) + (u + unit j) + t by ac_rfl]
    · intro a ha
      constructor
      · exact abs_bound (U e) (fun u j => T (π (G.src e) + u + t) j a)
          (hU e).2.1 (fun u hu j => ((hv u hu j).2 a ha).1)
      · intro hne
        by_contra hfar
        apply hne
        apply Finset.sum_eq_zero
        intro u hu
        apply Finset.sum_eq_zero
        intro j _
        have hz : T (π (G.src e) + u + t) j a = 0 := by
          by_contra hnon
          exact hfar (nearby hu (((hv u hu j).2 a ha).2 hnon))
        rw [hz, mul_zero]

end Rounding.Graph
