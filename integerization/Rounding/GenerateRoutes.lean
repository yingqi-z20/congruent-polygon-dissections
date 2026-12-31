module

public import Rounding.Lattice

@[expose] public section

/-! Uniform transfer of generating translations to bounded graph paths. -/

noncomputable section
namespace Rounding.Generate
open scoped Classical

variable {Γ : AddSubgroup ℂ} {d Q B n m : ℕ} {P : Γ →+ Grid d}
    {R : ℝ} {D : Finset Γ} {V E : Type} {G : Graph V E}
    {Δ : Set Γ}

def Steps (G : Graph V E) (s : Γ → V) (Δ : Set Γ) (m : ℕ) : Prop :=
  ∀ a b, b ∈ Δ → G.Link (s a) (s (a+b)) m

/-- Quantify over components before constructing any chart. -/
def Works (Δ : Set Γ) (m : ℕ) (b : Γ) (k : ℕ) : Prop :=
  ∀ {V E : Type} (G : Graph V E) (s : Γ → V), Steps G s Δ m →
    ∀ a : Γ, G.Link (s a) (s (a+b)) k

theorem exists_steps (Δ : Set Γ) (m : ℕ) (b : Γ) (h : b ∈ AddSubgroup.closure Δ) :
    ∃ k, Works Δ m b k := by
  induction h using AddSubgroup.closure_induction with
  | mem b hb => exact ⟨m,fun _ _ hs a => hs a b hb⟩
  | zero =>
    refine ⟨0,?_⟩
    intro V E G s _ a
    rw [add_zero]
    exact .refl G _ _
  | add b c _ _ hb hc =>
    obtain ⟨k,hk⟩ := hb
    obtain ⟨l,hl⟩ := hc
    refine ⟨k+l,?_⟩
    intro V E G s hs a
    rw [← add_assoc]
    exact (hk G s hs a).trans (hl G s hs (a+b))
  | neg b _ hb =>
    obtain ⟨k,hk⟩ := hb
    refine ⟨k,?_⟩
    intro V E G s hs a
    have h := (hk G s hs (a + -b)).symm
    rwa [add_assoc,neg_add_cancel,add_zero] at h

/-- One folding path, a word in the generators, and the reverse folding path.
The chosen bound does not mention the graph, chart or representative map. -/
def K (Δ : Set Γ) (hΔ : AddSubgroup.closure Δ = ⊤) (n m : ℕ) (b : Γ) : ℕ :=
  n + Nat.find (exists_steps Δ m b (by rw [hΔ]; exact AddSubgroup.mem_top _)) + n

theorem route (hΔ : AddSubgroup.closure Δ = ⊤) (x : V → Γ) (s : Γ → V)
    (hf : ∀ v, G.Link v (s (x v)) n) (hs : Steps G s Δ m) (v w : V) :
    G.Link v w (K Δ hΔ n m (x w - x v)) := by
  have hh := Nat.find_spec (exists_steps Δ m (x w - x v)
    (by rw [hΔ]; exact AddSubgroup.mem_top _)) G s hs (x v)
  rw [add_comm (x v),sub_add_cancel] at hh
  exact ((hf v).trans hh).trans (hf w).symm

theorem route_finite (hΔ : AddSubgroup.closure Δ = ⊤) (n m : ℕ) (T : Finset Γ) :
    ∃ k, ∀ {V E : Type} (G : Graph V E) (x : V → Γ) (s : Γ → V),
      (∀ v, G.Link v (s (x v)) n) → Steps G s Δ m → ∀ v w, x w - x v ∈ T → G.Link v w k := by
  refine ⟨T.sup (K Δ hΔ n m),?_⟩
  intro V E G x s hf hs v w h
  exact (route hΔ x s hf hs v w).mono (Finset.le_sup h)

end Rounding.Generate
