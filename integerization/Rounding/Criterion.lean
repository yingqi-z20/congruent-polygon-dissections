module

public import Rounding.Hypotheses

@[expose] public section
/-! End-to-end exact balance for bounded layers and finitely many
labelled translations. Geometric and algebraic assumptions are made on
the plane. No atlas, preliminary colouring, decomposition, smoothing
scale, or combinatorial matching is part of the input. -/
noncomputable section
namespace Rounding
open MeasureTheory Set
open scoped Classical
variable {Γ : AddSubgroup ℂ} {I S T H J : Type} [Group H]
    [MulAction H I] [MulAction H S] [MulAction H T]
    {D U : Set ℂ} {P : Pattern Γ I S T} {sym : P.Symmetry H D}
    {d : ℕ} {f w : I → ℂ → ℝ}

namespace Pattern.Symmetry
variable [Fintype I]

/-- Either a signed integral flow, or a pairing of orbit representatives.
In the latter case the actual routing is supplied by the proof. -/
def Witness (sym : P.Symmetry H D) : Prop :=
  (∃ f : I → ℂ → ℝ, P.UnitFlow D f ∧ (∀ i, Piecewise D (f i)) ∧
    (∀ i, ∀ x ∈ D, ∃ k : ℤ, f i x = k) ∧
    (∀ i, ∀ x ∈ D, ∀ h : H, f (h • i) (sym.move h (.inl (P.src i)) x) = f i x)) ∨
  (∃ J : Type, Finite J ∧ Nonempty (sym.Representatives J))

/-- The actual weights need not be invariant under the group. -/
structure Weights (P : Pattern Γ I S T) (D : Set ℂ) (w : I → ℂ → ℝ) : Prop where
  legal : ∀ i, Piecewise D (fun x => x ∈ P.legal i)
  unit : P.UnitFlow D w
  tests : ∀ i, Piecewise D (w i)
  strict : ∀ i, ∀ x ∈ D, x ∈ P.legal i → 0 < w i x ∧ w i x < 1

theorem Weights.mono (h : Weights P D w) (hu : U ⊆ D) : Weights P U w :=
  ⟨fun i => (h.legal i).mono hu,unit_mono h.unit hu,fun i => (h.tests i).mono hu,
    fun i x hx => h.strict i x (hu hx)⟩

theorem Witness.restrict (hw : sym.Witness) (hu : U ⊆ D)
    (hs : ∀ h x, sym.g h x ∈ U ↔ x ∈ U) (ha : ∀ x ∈ U, ∀ a : Γ, x + (a:ℂ) ∈ U) : (sym.restrict hu hs ha).Witness := by
  rcases hw with ⟨f,hf,hp,hi,he⟩|⟨J,hJ,⟨A⟩⟩
  · exact .inl ⟨f,unit_mono hf hu,fun i => (hp i).mono hu,
      fun i x hx => hi i x (hu hx),fun i x hx => he i x (hu hx)⟩
  · exact .inr ⟨J,hJ,⟨A.restrict hu hs ha⟩⟩

variable [Fintype H]

theorem Witness.certify (hw : sym.Witness) (X : sym.Geometry d) (hr : Weights P D w)
    (hl : ∀ u, Piecewise D (fun x => x ∈ P.layer u)) :
    ∃ f, sym.Certificate f w := by
  rcases hw with ⟨f,hf,hp,hi,he⟩|⟨J,hJ,⟨A⟩⟩
  · exact ⟨f,hl,hr.legal,hf,hr.unit,hp,hr.tests,hi,he,hr.strict⟩
  · let _ := Fintype.ofFinite J
    exact A.certificate X hl hr.legal hr.unit hr.tests hr.strict

variable [Module.Finite ℤ Γ] [Fintype S] [Fintype T]

/-- The transitive version. The output specifies exactly one legal edge
at every generic source and target, compatibly with the full symmetry group. -/
theorem exact_balance (sym : P.Symmetry H D) (h : sym.Hypotheses d)
    (ht : ∀ i j : I, ∃ g : H, g • i = j)
    (hb : ∃ R : ℝ, ∀ u x, x ∈ P.layer u → ‖x‖ ≤ R)
    (hl : ∀ u, Piecewise D (fun x => x ∈ P.layer u))
    (hw : sym.Witness) (hr : Weights P D w) :
    ∃ U ⊆ D, Dense U ∧ (∀ᵐ x ∂volume, x ∈ U) ∧ (OffLines D → OffLines U) ∧
      (∀ g x, sym.g g x ∈ U ↔ x ∈ U) ∧ (∀ x ∈ U, ∀ a : Γ, x + (a:ℂ) ∈ U) ∧
      ∃ selected : I → ℂ → Prop, P.Matched U selected ∧
        (∀ g : H, ∀ i x, x ∈ U → (selected (g • i) (sym.move g (.inl (P.src i)) x) ↔ selected i x)) ∧
        (∀ i, Piecewise U (selected i)) := by
  obtain ⟨U,hu,hae,hlines,hs,ha,⟨X⟩⟩ := h.geometry hb
  obtain ⟨f,hf⟩ := (hw.restrict hu hs ha).certify X (hr.mono hu) (fun u => (hl u).mono hu)
  exact ⟨U,hu,Measure.dense_of_ae hae,hae,hlines,hs,X.add,X.exact h.dimension h.dense hae ht hf⟩

/-- A free and transitive label action gives a closed common prototype
for each pair of layers. All labels agree with the matching on the same
invariant dense set of full plane measure. -/
theorem exact_dissection (sym : P.Symmetry H D) (h : sym.Hypotheses d)
    (hreg : ∀ i j : I, ∃! g : H, g • i = j)
    (hs : ∀ s, Tiling.Polygons (P.source s)) (ht : ∀ t, Tiling.Polygons (P.target t))
    (hw : sym.Witness) (hr : Weights P D w) :
    ∃ U ⊆ D, Dense U ∧ (∀ᵐ x ∂volume, x ∈ U) ∧ (OffLines D → OffLines U) ∧
      (∀ g x, sym.g g x ∈ U ↔ x ∈ U) ∧ (∀ a : Γ, ∀ x, x + (a:ℂ) ∈ U ↔ x ∈ U) ∧
      ∃ selected : I → ℂ → Prop, P.Matched U selected ∧
        (∀ g : H, ∀ i x, x ∈ U → (selected (g • i) (sym.move g (.inl (P.src i)) x) ↔ selected i x)) ∧
        (∀ i, Piecewise U (selected i)) ∧
        ∀ i, let Q := closure {x : ℂ | x ∈ U ∧ selected i x}
          (∀ x ∈ U, x ∈ Q ↔ selected i x) ∧
          Tiling.Tiles (P.source (P.src i)) Q (sym.fromSource i) ∧
          Tiling.Tiles (P.target (P.dst i)) Q (sym.atTarget i) := by
  let _ := countable_group Γ
  obtain ⟨V,hv,_,hae,hvlines,hg,ha,sel,hm,he,hp⟩ := sym.exact_balance h
    (fun i j => (hreg i j).exists) (layer_bound hs ht)
    (fun u => (layer_polygons hs ht u).piecewise.mono (subset_univ _)) hw hr
  obtain ⟨U,hu,hd,hm',hulines,hg',ha',htiles⟩ :=
    (sym.restrict hv hg ha).tiles_on hae ha hreg hs ht sel hm hp he
  refine ⟨U,hu.trans hv,hd,hm',hulines ∘ hvlines,hg',ha',sel,?_,fun g i x hx => he g i x (hu hx),
    fun i => (hp i).mono hu,htiles⟩
  exact ⟨fun i x hx => hm.legal i x (hu hx),fun s x hx => hm.outgoing s x ⟨hx.1,hu hx.2⟩,
    fun t y hy => hm.incoming t y ⟨hy.1,hu hy.2⟩⟩

end Pattern.Symmetry
end Rounding
