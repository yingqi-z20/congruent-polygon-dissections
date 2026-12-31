module

public import Rounding.Link

@[expose] public section

/-! The three families of short lifts used in the lattice averaging
argument all fit in the same enlarged finite window. -/

noncomputable section
namespace Rounding.Graph
open scoped Classical

variable {V E : Type} {d B N r : ℕ}

private theorem enlarge {x y : Grid d} {a b : ℕ} (h : y ∈ box x a) (hab : a ≤ b) :
    y ∈ box x b := by
  exact mem_box.mpr fun i => (mem_box.mp h i).trans (by exact_mod_cast hab)

private theorem one_step (x : Grid d) (j : Fin d) : x + unit j ∈ box x 1 := by
  apply mem_box.mpr
  intro i
  by_cases h : i = j
  · subst i
    simp [unit]
  · simp [unit, Pi.single_eq_of_ne h]

private theorem short_chain {G : Graph V E} {S : Finset E} {π : V → Grid d}
    (hlink : ∀ x y, π y ∈ box (π x) 1 → G.Link x y B)
    (hbig : ∀ e, π (G.src e) ∈ box 0 (N+2*r+B+B^2) → e ∈ S)
    (hspan : ∀ e, π (G.dst e) ∈ box (π (G.src e)) B)
    (x y : V) (hx : π x ∈ box (0 : Grid d) (N+2*r+B)) (hy : π y ∈ box (π x) 1) :
    ∃ w, G.Chain S w x y ∧ ∀ a ∈ S, |w a| ≤ (B : ℝ) ∧
      (w a ≠ 0 → π (G.src a) ∈ box (π x) (B^2)) := by
  apply (hlink x y hy).chain S π hspan
  intro e he
  apply hbig
  apply mem_box.mpr
  intro j
  have ht := abs_sub_le (π (G.src e) j) (π x j) ((0 : Grid d) j)
  have h1 := mem_box.mp hx j
  have h2 := mem_box.mp he j
  omega

private theorem near_short {G : Graph V E} {S : Finset E} {π : V → Grid d}
    {x : Grid d} {w : E → ℝ} (h : ∀ a ∈ S, |w a| ≤ (B : ℝ) ∧
      (w a ≠ 0 → π (G.src a) ∈ box x (B^2))) :
    G.Near S π x (liftBound B d) w := by
  intro a ha
  obtain ⟨hb, hl⟩ := h a ha
  exact ⟨hb.trans (by exact_mod_cast (show B ≤ liftBound B d by unfold liftBound; omega)),
    fun hn => enlarge (hl hn) (by unfold liftBound; omega)⟩

variable (G : Graph V E)

theorem lift_links (S : Finset E) (π : V → Grid d) (rep : Grid d → V) (B N r : ℕ)
    (_hd : 2 ≤ d) (_hB : 1 ≤ B)
    (hlink : ∀ x y, π y ∈ box (π x) 1 → G.Link x y B)
    (hrep : ∀ z, π (rep z) = z)
    (hbig : ∀ e, π (G.src e) ∈ box 0 (N+2*r+B+B^2) → e ∈ S)
    (hspan : ∀ e, π (G.dst e) ∈ box (π (G.src e)) B) :
    ∃ T : Grid d → Fin d → E → ℝ,
      (∀ x ∈ box (0 : Grid d) (N+2*r+B), ∀ j,
        G.Chain S (T x j) (rep x) (rep (x+unit j)) ∧ ∀ a ∈ S,
          |T x j a| ≤ (B : ℝ) ∧ (T x j a ≠ 0 → π (G.src a) ∈ box x (B^2))) ∧
      (∀ x : V, π x ∈ box (0 : Grid d) N →
        ∃ w : E → ℝ, G.Chain S w x (rep (π x)) ∧ G.Near S π (π x) (liftBound B d) w) ∧
      ∀ u ∈ box (0 : Grid d) (N+2*r), ∀ v ∈ box u 1,
        ∃ w : E → ℝ, G.Chain S w (rep u) (rep v) ∧ G.Near S π u (liftBound B d) w := by
  have pair (u : Grid d) (hu : u ∈ box 0 (N+2*r+B)) (v : Grid d) (hv : v ∈ box u 1) :
      ∃ w : E → ℝ, G.Chain S w (rep u) (rep v) ∧ ∀ a ∈ S, |w a| ≤ (B : ℝ) ∧
        (w a ≠ 0 → π (G.src a) ∈ box u (B^2)) := by
    have h := short_chain hlink hbig hspan (rep u) (rep v) (by rw [hrep]; exact hu)
      (by rw [hrep, hrep]; exact hv)
    rw [hrep] at h
    exact h
  let T (x : Grid d) (j : Fin d) : E → ℝ :=
    if hx : x ∈ box 0 (N+2*r+B) then (pair x hx _ (one_step x j)).choose else 0
  refine ⟨T, ?_, ?_, ?_⟩
  · intro x hx j
    unfold T
    rw [dite_eq_left hx]
    exact (pair x hx _ (one_step x j)).choose_spec
  · intro x hx
    obtain ⟨w, hw, hn⟩ := short_chain hlink hbig hspan x (rep (π x))
      (enlarge hx (by omega)) (by rw [hrep]; simp)
    exact ⟨w, hw, near_short hn⟩
  · intro u hu v hv
    obtain ⟨w, hw, hn⟩ := pair u (enlarge hu (by omega)) v hv
    exact ⟨w, hw, near_short hn⟩

end Rounding.Graph
