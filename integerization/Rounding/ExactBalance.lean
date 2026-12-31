module

public import Rounding.PatternRealization
public import Rounding.PatternNeutral
public import Rounding.PatternGlue
public import Rounding.PatternColour
public import Rounding.PatternRead
public import Rounding.PatternTiles

@[expose] public section
/-! From a finite signed certificate and strict real weights to an
equivariant polygonal matching. The real weights need no symmetry.
All witnesses for the analytic estimates disappear from the decision rule. -/
noncomputable section
namespace Rounding.Pattern.Symmetry
open scoped Classical
open MeasureTheory

variable {Γ : AddSubgroup ℂ} {I S T H : Type} [Group H] [Fintype H]
    [Fintype I] [Fintype S] [Fintype T] [MulAction H I] [MulAction H S] [MulAction H T]
    {D : Set ℂ} {P : Pattern Γ I S T} {sym : P.Symmetry H D} {d B C L : ℕ}
    {X : sym.Geometry d} {f w W : I → ℂ → ℝ} {z : ℂ} {p : ℕ → Size} {ε : ℝ}

/-- Input on the generic domain. The underlying sets and functions are
tested by finitely many affine comparisons on that domain. -/
structure Certificate (sym : P.Symmetry H D) (f w : I → ℂ → ℝ) : Prop where
  layers : ∀ u, Piecewise D (fun x => x ∈ P.layer u)
  legal : ∀ i, Piecewise D (fun x => x ∈ P.legal i)
  signed : P.UnitFlow D f
  real : P.UnitFlow D w
  signed_tests : ∀ i, Piecewise D (f i)
  real_tests : ∀ i, Piecewise D (w i)
  integer : ∀ i, ∀ x ∈ D, ∃ k : ℤ, f i x = k
  invariant : ∀ i, ∀ x ∈ D, ∀ h : H, f (h • i) (sym.move h (.inl (P.src i)) x) = f i x
  strict : ∀ i, ∀ x ∈ D, x ∈ P.legal i → 0 < w i x ∧ w i x < 1

/-- Each coordinate class has its own graph, with its own vertices and edges.
The rule nevertheless gives one predicate on physical edge starts. -/
theorem Geometry.exact (X : sym.Geometry d) (hd : 2 ≤ d) (hΓ : Dense (Γ : Set ℂ))
    (hD : ∀ᵐ x ∂volume, x ∈ D) (ht : ∀ i j : I, ∃ h : H, h • i = j)
    (cert : sym.Certificate f w) :
    ∃ selected : I → ℂ → Prop, P.Matched D selected ∧
      (∀ h : H, ∀ i x, x ∈ D → (selected (h • i) (sym.move h (.inl (P.src i)) x) ↔ selected i x)) ∧
      (∀ i, Piecewise D (selected i)) := by
  have hb (i : I) : Bornology.IsBounded (P.legal i) := by
    refine (show Bornology.IsBounded (Metric.closedBall (0:ℂ) X.R) from Metric.isBounded_closedBall).subset ?_
    intro x hx
    rw [Metric.mem_closedBall,dist_zero_right]
    exact X.bound (.inl (P.src i)) x (P.ends _ _ hx).1
  obtain ⟨u,B₀,ε,W,hε,hf,hu,hs,hW,hdiff,hwe⟩ := sym.neutral hD X.add hb ht f w
    cert.signed cert.real cert.signed_tests cert.real_tests cert.integer cert.invariant cert.strict
  let B := X.minimum + B₀ + 1
  have hB : X.minimum ≤ B := by unfold B; omega
  have hi : Fintype.card I ≤ B :=
    (Nat.le_add_left _ _).trans (X.capacity_le.trans hB)
  have hf' (i : I) (x : ℂ) (hx : x ∈ D) : |f i x| ≤ (B:ℝ) :=
    (hf i x hx).trans (Nat.cast_le.mpr (by unfold B; omega))
  obtain ⟨L,p,hL,hfit,rule⟩ := physical_rule P.v W hW X.onto hΓ X.periods hd
    (show 1 ≤ B from Nat.succ_pos _) hε
  obtain ⟨C,col,port,hc,hp,hce,hpe,hproper⟩ :=
    sym.colours (d := d) X.free X.physical_free X.add X.bound hi L
  let F (z : ℂ) (hz : z ∈ D) :=
    (X.atlas hB z hz).roundFlow (P.labels z col port) L p (P.flow z f)
  have ht' (z : ℂ) (hz : z ∈ D) : (X.atlas hB z hz).Proper (P.labels z col port) L :=
    hproper z hz _ (X.dist hB hz)
  obtain ⟨selected,hm,he,hread⟩ := sym.glue X.add F
    (fun z hz => X.perfect hB hz _ (ht' z hz) rule cert.signed hu cert.integer hf' hs hdiff hwe)
    (fun _ hz => X.compatible hB hz hce hpe cert.invariant ht' hL hfit)
  refine ⟨selected,hm,he,?_⟩
  exact P.piecewise_selected X.add cert.layers cert.legal f col port (Geometry.axes sym)
    X.grid cert.signed_tests hc hp (Geometry.axes_tests sym) (X.atlas hB)
    (fun _ hz => X.dist hB hz) (fun _ hz => X.chart_at hB hz)
    ht' p hL hfit selected hread

/-- The same compact prototype covers the two layers by their stabilizers,
with pairwise disjoint interiors. On the target side the shift precedes
the stabilizer action. -/
theorem Geometry.closed_tiles [Countable Γ] (X : sym.Geometry d) (hd : 2 ≤ d)
    (hΓ : Dense (Γ : Set ℂ)) (hD : ∀ᵐ x ∂volume, x ∈ D)
    (hreg : ∀ i j : I, ∃! h : H, h • i = j)
    (hs : ∀ s, Tiling.Polygons (P.source s)) (ht : ∀ t, Tiling.Polygons (P.target t))
    (cert : sym.Certificate f w) :
    ∃ selected : I → ℂ → Prop, P.Matched D selected ∧
      (∀ h : H, ∀ i x, x ∈ D → (selected (h • i) (sym.move h (.inl (P.src i)) x) ↔ selected i x)) ∧
      (∀ i, Piecewise D (selected i)) ∧
      ∀ i, ∃ Q : Set ℂ, IsClosed Q ∧ (∀ᵐ x ∂volume, x ∈ Q ↔ selected i x) ∧
        Tiling.Tiles (P.source (P.src i)) Q (sym.fromSource i) ∧
        Tiling.Tiles (P.target (P.dst i)) Q (sym.atTarget i) := by
  obtain ⟨sel,hm,he,hp⟩ := X.exact hd hΓ hD (fun i j => (hreg i j).exists) cert
  exact ⟨sel,hm,he,hp,sym.tiles hD X.add hreg hs ht sel hm hp he⟩

end Rounding.Pattern.Symmetry
