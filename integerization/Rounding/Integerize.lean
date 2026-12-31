module

public import Rounding.Induction
public import Rounding.Metric
public import Rounding.Schedule

@[expose] public section

/-! Lemma E. The same sizes work for every graph and all input values
with the prescribed bounds. In particular the quantifiers over the
graphs, flows and temporary colours follow the choice of sizes. -/
noncomputable section
namespace Rounding

variable {d B C L k R : ℕ} {M ε : ℝ} {p : ℕ → Size}
  {V E : Type} {G : Graph V E} {f g : E → ℝ}

theorem plan_exists (hd : 2 ≤ d) (hB : 1 ≤ B) (M : ℝ) (hε : 0 < ε)
    (hr : newRadius B d ≤ R) :
    ∃ L : ℕ, ∃ p : ℕ → Size, Plan d B R M ε L p := by
  have hj : (0 : ℝ) < Cover.J B d := Nat.cast_pos.mpr (Nat.succ_pos _)
  let α := ε / (Cover.J B d : ℝ)
  have hα : 0 < α := div_pos hε hj
  obtain ⟨L,p,m,hL,hm,hs⟩ := schedule d B R (Cover.J B d) M α hd hB hα
  exact ⟨L,p,hd,hL,hr,α,m,hα,(mul_div_cancel₀ _ hj.ne').le,hm,hs⟩

/-- Uniform local rounding for directed multigraph components.
B bounds incidence, fibres, edge spans, short connecting paths, and
the absolute initial integer values. No choice depends on g. -/
theorem integerization (d B k : ℕ) (M ε : ℝ) (hd : 2 ≤ d) (hB : 1 ≤ B) (hε : 0 < ε) :
    ∃ L : ℕ, ∃ p : ℕ → Size, B ≤ L ∧
      (∀ i < Cover.J B d, core B L + (p i).w ≤ outer B L) ∧
      ∀ {V E : Type} {G : Graph V E} (A : Atlas G d B) {C : ℕ} (t : Labels V E B C),
        A.Proper t L → ∀ f g : E → ℝ, Bounded B f → Interior ε g →
        G.CircuitSum k M (f-g) → A.Rounded f (A.roundFlow t L p f) := by
  obtain ⟨L,p,h⟩ := plan_exists hd hB M hε (le_max_right (B*k) (newRadius B d))
  exact ⟨L,p,h.large,h.fits,fun {V E G} A {C} t ht f g hf hg hfg =>
    Atlas.roundFlow_correct h ht hf hg hfg⟩

theorem Atlas.exists_labels (A : Atlas G d B) (L : ℕ) :
    ∃ C, ∃ t : Labels V E B C, A.Proper t L := by
  by_cases hv : Nonempty V
  · obtain ⟨c⟩ := hv
    exact ⟨_,⟨A.temp c (Cover.conflict B L),A.port⟩, A.initial c L, A.port_inj⟩
  · exact ⟨1,⟨fun _ => 0,A.port⟩,fun x => (hv ⟨x⟩).elim,A.port_inj⟩

/-- The ordinary graph statement when temporary labels are not supplied. -/
theorem Atlas.exists_rounded (A : Atlas G d B) (hd : 2 ≤ d) (hε : 0 < ε)
    (hf : Bounded B f) (hg : Interior ε g) (hz : G.CircuitSum k M (f-g)) :
    ∃ F, A.Rounded f F := by
  obtain ⟨L,p,_,_,h⟩ := integerization d B k M ε hd A.geom.pos hε
  obtain ⟨C,t,ht⟩ := A.exists_labels L
  exact ⟨_,h A t ht f g hf hg hz⟩

end Rounding
