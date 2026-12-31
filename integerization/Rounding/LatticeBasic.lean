module

public import Rounding.Metric
public import Mathlib.Analysis.Complex.Basic

@[expose] public section

/-! Project a bounded component of the orbit graph onto the integral grid.
The constants and the routing function are shared across all components. -/

noncomputable section
namespace Rounding.Lattice
open scoped Classical

variable {Γ : AddSubgroup ℂ} {d Q B : ℕ} {P : Γ →+ Grid d}
    {R : ℝ} {D : Finset Γ} {K : Γ → ℕ} {V E : Type} {G : Graph V E}

def Discrete (P : Γ →+ Grid d) : Prop :=
  ∀ r : ℝ, {a : Γ | P a = 0 ∧ ‖(a:ℂ)‖ ≤ r}.Finite

structure Component (G : Graph V E) (P : Γ →+ Grid d) (Q : ℕ) (R : ℝ)
    (D : Finset Γ) (K : Γ → ℕ) where
  x : V → Γ
  width : ∀ v w, ‖((x w - x v : Γ) : ℂ)‖ ≤ R
  cover : ∀ a : Γ, ∃ v, P (a - x v) = 0
  step : ∀ e, x (G.dst e) - x (G.src e) ∈ D
  route : ∀ v w, G.Link v w (K (x w - x v))
  same : Γ → Finset V
  mem_same : ∀ a v, v ∈ same a ↔ x v = a
  count : ∀ a, (same a).card ≤ Q
  star : V → Finset E
  mem_star : ∀ v e, e ∈ star v ↔ G.src e = v ∨ G.dst e = v
  degree : ∀ v, (star v).card ≤ Q

theorem cover_of_subgroup {L : AddSubgroup Γ} {x : V → Γ}
    (hle : L ≤ P.ker) (h : ∀ a : Γ, ∃ v, a - x v ∈ L) : ∀ a : Γ, ∃ v, P (a - x v) = 0 := by
  intro a
  obtain ⟨v,hv⟩ := h a
  exact ⟨v, hle hv⟩

/-- Bounded subsets of any fixed fibre are finite by subtraction of one point. -/
theorem Discrete.finite_fiber (hd : Discrete P) (r : ℝ) (z : Grid d) :
    {a : Γ | P a = z ∧ ‖(a:ℂ)‖ ≤ r}.Finite := by
  by_cases h : ∃ b : Γ, P b = z ∧ ‖(b:ℂ)‖ ≤ r
  · obtain ⟨b,hb,hr⟩ := h
    refine Set.Finite.of_injOn (f := fun a => a - b) ?_ ?_ (hd (r+r))
    · rintro a ⟨ha,ha'⟩
      exact ⟨by rw [map_sub,ha,hb,sub_self],by
        rw [AddSubgroup.coe_sub]
        exact (norm_sub_le _ _).trans (add_le_add ha' hr)⟩
    · intro a _ a' _ he
      exact sub_left_inj.mp he
  · exact Set.finite_empty.subset fun a ha => False.elim (h ⟨a,ha⟩)

theorem Discrete.finite_window (hd : Discrete P) (r : ℝ) (s : Finset (Grid d)) :
    {a : Γ | P a ∈ s ∧ ‖(a:ℂ)‖ ≤ r}.Finite := by
  refine (s.finite_toSet.biUnion
    (t := fun z => {a : Γ | P a = z ∧ ‖(a:ℂ)‖ ≤ r}) (fun z _ => hd.finite_fiber r z)).subset ?_
  rintro a ⟨ha,hr⟩
  exact Set.mem_iUnion₂.mpr ⟨P a,ha,rfl,hr⟩

/-- All possible bounded displacements whose projections lie in the indicated box. -/
def moves (P : Γ →+ Grid d) (hd : Discrete P) (R : ℝ) (m : ℕ) : Finset Γ :=
  (hd.finite_window R (box 0 m)).toFinset

@[simp] theorem mem_moves (hd : Discrete P) (a : Γ) (m : ℕ) :
    a ∈ moves P hd R m ↔ P a ∈ box 0 m ∧ ‖(a:ℂ)‖ ≤ R :=
  Set.Finite.mem_toFinset _

def span (P : Γ →+ Grid d) (D : Finset Γ) : ℕ :=
  D.sup fun a => Finset.univ.sup fun i => (P a i).natAbs

theorem le_span {a : Γ} (ha : a ∈ D) (i : Fin d) : |P a i| ≤ (span P D : ℤ) := by
  have hi : (P a i).natAbs ≤ Finset.univ.sup (fun j => (P a j).natAbs) :=
    Finset.le_sup (f := fun j => (P a j).natAbs) (Finset.mem_univ i)
  have hb : (P a i).natAbs ≤ span P D :=
    hi.trans (Finset.le_sup (f := fun b => Finset.univ.sup fun j => (P b j).natAbs) ha)
  simpa only [Int.natCast_natAbs] using Int.ofNat_le.mpr hb

/-- A single bound for the edge span, local routes, fibre sizes and degrees.
There is no graph or vertex parameter in this definition. -/
def bound (P : Γ →+ Grid d) (hd : Discrete P) (Q : ℕ) (R : ℝ)
    (D : Finset Γ) (K : Γ → ℕ) : ℕ :=
  1 + Q + span P D + (moves P hd R 1).sup K + (hd R).toFinset.card * Q

theorem le_bound (P : Γ →+ Grid d) (hd : Discrete P) (Q : ℕ) (R : ℝ)
    (D : Finset Γ) (K : Γ → ℕ) : Q ≤ bound P hd Q R D K := by
  unfold bound
  omega

end Rounding.Lattice
