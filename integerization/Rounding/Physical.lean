module

public import Rounding.BalanceRule
public import Rounding.Periodize
public import Rounding.Fold

@[expose] public section

/-! The physical form of exact balance with a supplied signed integer flow. -/
noncomputable section
namespace Rounding
open MeasureTheory
open scoped Classical
variable {Γ : AddSubgroup ℂ} {I V E : Type} {d B Q : ℕ}
    {P : Γ →+ Grid d} {R : ℝ} {D : Finset Γ} {K : Γ → ℕ}
    {G : Graph V E} {ε : ℝ}

structure NeutralData (W : I → ℂ → ℝ) : Prop where
  bound : ∀ i, ∃ k : ℝ, ∀ x, |W i x| ≤ k
  support : ∀ i, Bornology.IsBounded (Function.support (W i))
  integrable : ∀ i, Integrable (W i) volume
  continuous : ∀ i, ∀ᵐ x ∂volume, ContinuousAt (W i) x
  neutral : ∀ i, (∫ x, W i x ∂volume) = 0

structure Realization (A : Atlas G d B) (P : Γ →+ Grid d) (W : I → ℂ → ℝ)
    (v : I → Γ) (z : E → ℝ) where
  Q : ℕ
  R : ℝ
  moves : Finset Γ
  K : Γ → ℕ
  S : Lattice.Component G P Q R moves K
  c : V
  chart : ∀ x, A.π c x = P (S.x x) - P (S.x c)
  base : ℂ
  kind : E → I
  step : ∀ e, S.x (G.dst e) - S.x (G.src e) = v (kind e)
  inj : ∀ e f, kind e = kind f → S.x (G.src e) = S.x (G.src f) → e = f
  value : ∀ e, z e = W (kind e) (base + (S.x (G.src e) : ℂ))
  full : ∀ i (a : Γ), W i (base + (a : ℂ)) ≠ 0 →
    ∃ e, kind e = i ∧ S.x (G.src e) = a

def PhysicalRule (P : Γ →+ Grid d) (W : I → ℂ → ℝ) (v : I → Γ)
    (B : ℕ) (ε : ℝ) (L : ℕ) (p : ℕ → Size) : Prop :=
  ∀ {V E : Type} {G : Graph V E} (A : Atlas G d B) {C : ℕ} (t : Labels V E B C),
    A.Proper t L → ∀ f w : E → ℝ, Bounded B f → Interior ε w → A.Conserved (f-w) →
    Realization A P W v (f-w) →
    A.Rounded f (A.roundFlow t L p f) ∧
    A.fromTable t L p (lookup d B C L p) f = A.roundFlow t L p f

/-- The chosen period lattice need not be preserved by any symmetries.
Instead the entire test is performed at one root of each component. -/
theorem physical_rule [Fintype I] (v : I → Γ) (W : I → ℂ → ℝ)
    (hW : NeutralData W) (hp : Function.Surjective P) (hΓ : Dense (Γ : Set ℂ))
    (hL : LatticeFacts (periods P)) (hd : 2 ≤ d) (hB : 1 ≤ B) (hε : 0 < ε) :
    ∃ L : ℕ, ∃ p : ℕ → Size, B ≤ L ∧
      (∀ i < Cover.J B d, core B L + (p i).w ≤ outer B L) ∧
      PhysicalRule P W v B ε L p := by
  obtain ⟨τ,hτ,hdense,_⟩ := dense_rotation P hp hΓ
  obtain ⟨S,a,ha,hs,havg⟩ := periodize_average hL τ hdense W hW.bound hW.support
    hW.integrable hW.continuous hW.neutral _ (tolerance_pos d B (Fintype.card I) hε)
  obtain ⟨L,p,hL',hfit,h⟩ := balance_rule I d B ε hd hB hε S a ha hs
  refine ⟨L,p,hL',hfit,?_⟩
  intro V E G A C t ht f w hf hw hc Y
  refine h A t ht Y.c Y.kind (fun i => P (v i)) ?_ f w hf hw hc ?_
  · intro e
    rw [Y.chart,Y.chart]
    exact Fold.shift Y.S Y.kind v Y.step Y.c e
  · intro x i
    let origin : ℂ ⧸ periods P := QuotientAddGroup.mk (Y.base + (Y.S.x Y.c : ℂ))
    have hF := Fold.flux Y.S hp τ hτ Y.kind (f-w) Y.base W (fun i => periodize (periods P) (W i))
      Y.inj Y.value Y.full (fun i => periodize_mk _ (W i)) Y.c
    refine le_trans (le_of_eq (congrArg abs (Finset.sum_congr rfl ?_))) (havg (origin + τ x) i)
    intro u _
    rw [funext Y.chart,hF]
    change a u * periodize (periods P) (W i) (origin + τ (x+u)) = _
    rw [map_add τ,← add_assoc]

end Rounding
