module

public import Rounding.ExactBalance
public import Rounding.Representatives
public import Rounding.RouteLocal
public import Rounding.RouteTests
public import Rounding.RouteSum
public import Rounding.PairExpand

@[expose] public section

/-! The alternative finite certificate from a pairing of orbit representatives.
The given paths need only exist; routing is chosen separately for each finite
pattern of legal edge starts. -/
noncomputable section
namespace Rounding.Pattern.Symmetry
open scoped Classical
open MeasureTheory

variable {Γ : AddSubgroup ℂ} {I S T H : Type} [Group H] [Fintype H]
    [Fintype I] [MulAction H I] [MulAction H S] [MulAction H T]
    {D : Set ℂ} {P : Pattern Γ I S T} {sym : P.Symmetry H D} {d B C L : ℕ}
    {X : sym.Geometry d} {f w W : I → ℂ → ℝ} {z : ℂ} {p : ℕ → Size} {ε : ℝ}

variable {J : Type}

omit [Fintype H] in
theorem Pairing.pair_current (A : sym.Pairing J)
    (hD : ∀ z ∈ D, ∀ a : Γ, z + (a:ℂ) ∈ D)
    (hl : ∀ i, Piecewise D (fun x => x ∈ P.legal i))
    (K : Γ → ℕ)
    (hr : ∀ z ∈ D, ∀ x y : P.V z, (P.graph z).Link x y (K (y.val.2 - x.val.2))) (j : J) :
    ∃ u, P.PairCurrent D (A.U j) (A.s j) (A.t j) (A.b j) u := by
  let r := P.steps (K (A.b j))
  have hex (z : ℂ) (hz : z ∈ D) (hu : z ∈ A.U j) :
      ∃ u, P.LocalCurrent r z (A.s j) (A.t j) (A.b j) u := by
    obtain ⟨hs,ht⟩ := A.ends j z hz hu
    let x : P.V z := ⟨(.inl (A.s j),0),by simp only [AddSubgroup.coe_zero,add_zero]; exact hs⟩
    let y : P.V z := ⟨(.inr (A.t j),A.b j),ht⟩
    have h := hr z hz x y
    change (P.graph z).Link x y (K (A.b j - 0)) at h
    rw [sub_zero] at h
    exact P.local_current rfl rfl h
  obtain ⟨u,hp,hu,hz⟩ := current_tests hD hl (A.tests j) hex
  exact P.sum_current hD u hp hu hz

theorem Representatives.signed_flow [Fintype J] (A : sym.Representatives J)
    (hD : ∀ z ∈ D, ∀ a : Γ, z + (a:ℂ) ∈ D)
    (hl : ∀ i, Piecewise D (fun x => x ∈ P.legal i))
    (K : Γ → ℕ)
    (hr : ∀ z ∈ D, ∀ x y : P.V z, (P.graph z).Link x y (K (y.val.2 - x.val.2))) :
    ∃ f : I → ℂ → ℝ, P.UnitFlow D f ∧ (∀ i, Piecewise D (f i)) ∧
      (∀ i, ∀ x ∈ D, ∃ k : ℤ, f i x = k) ∧
      (∀ i, ∀ x ∈ D, ∀ h : H, f (h • i) (sym.move h (.inl (P.src i)) x) = f i x) := by
  choose u hu using A.rotate.pair_current hD hl K hr
  exact A.rotate.expand u hu

theorem Representatives.certificate [Fintype J] (A : sym.Representatives J)
    (X : sym.Geometry d)
    (hlayer : ∀ u, Piecewise D (fun x => x ∈ P.layer u))
    (hl : ∀ i, Piecewise D (fun x => x ∈ P.legal i))
    (hw : P.UnitFlow D w) (hp : ∀ i, Piecewise D (w i))
    (hs : ∀ i, ∀ x ∈ D, x ∈ P.legal i → 0 < w i x ∧ w i x < 1) :
    ∃ f, sym.Certificate f w := by
  obtain ⟨f,hu,hf,hi,he⟩ := A.signed_flow X.add hl X.K X.route
  exact ⟨f,hlayer,hl,hu,hw,hf,hp,hi,he,hs⟩

end Rounding.Pattern.Symmetry
