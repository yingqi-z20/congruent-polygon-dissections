module

public import Rounding.PatternGeometry
public import Rounding.PatternLabels
public import Rounding.RuleIso

@[expose] public section
/-! The physical test for each component and the naturality of the output. -/
noncomputable section
namespace Rounding.Pattern.Symmetry
open scoped Classical
open MeasureTheory

variable {Γ : AddSubgroup ℂ} {I S T H : Type} [Group H]
    [Fintype I] [Fintype S] [Fintype T] [MulAction H I] [MulAction H S] [MulAction H T]
    {D : Set ℂ} {P : Pattern Γ I S T} {sym : P.Symmetry H D} {d B C L : ℕ}
    {X : sym.Geometry d} {f w W : I → ℂ → ℝ} {z : ℂ} {p : ℕ → Size} {ε : ℝ}

namespace Geometry
variable (X) (hB : X.minimum ≤ B) (hz : z ∈ D)

def realize (hf : P.UnitFlow D f) (hw : P.UnitFlow D w)
    (hW : ∀ i, ∀ x ∈ D, W i x = f i x - w i x)
    (he : ∀ i, ∀ x ∈ D, ∀ h : H, W (h • i) (sym.move h (.inl (P.src i)) x) = W i x) :
    Realization (X.atlas hB z hz) X.π W P.v (P.flow z f - P.flow z w) := by
  let c := (X.component hz 1).base X.onto 0
  let h := axes sym (z + (c.val.2 : ℂ)) c.val.1
  let y := sym.g h z + ((0:Γ):ℂ)
  let U := sym.iso z (X.add z hz) h 0
  have hy := X.add _ ((sym.stable h _).mpr hz) 0
  refine ⟨_,_,_,_,X.component hz h,c,fun _ => rfl,y,
    fun e => (U.edge e).val.1,?_,?_,?_,?_⟩
  · intro e
    change (U.vertex ((P.graph z).dst e)).val.2 -
      (U.vertex ((P.graph z).src e)).val.2 = P.v (U.edge e).val.1
    rw [U.src,U.dst]
    exact add_sub_cancel_left _ _
  · intro e a hi hx
    change (U.vertex ((P.graph z).src e)).val.2 =
      (U.vertex ((P.graph z).src a)).val.2 at hx
    rw [U.src,U.src] at hx
    exact U.edge.injective (Subtype.ext (Prod.ext hi hx))
  · intro e
    change f _ _ - w _ _ = W (U.edge e).val.1 (y + ((U.vertex ((P.graph z).src e)).val.2 : ℂ))
    rw [U.src]
    change _ = W (h • e.val.1) (y + ((U.edge e).val.2 : ℂ))
    dsimp only [U,y]
    rw [sym.edge_coord,he _ _ (X.add _ hz _),hW _ _ (X.add _ hz _)]
  · intro i a hne
    have hd := X.add y hy a
    have hl : y + (a:ℂ) ∈ P.legal i := by
      by_contra hn
      rw [hW _ _ hd,hf.illegal _ _ hd hn,hw.illegal _ _ hd hn,sub_self] at hne
      contradiction
    obtain ⟨e,he'⟩ := U.edge.surjective ⟨(i,a),hl⟩
    refine ⟨e,congrArg (fun j => j.val.1) he',?_⟩
    change (U.vertex ((P.graph z).src e)).val.2 = a
    rw [U.src,he']
    rfl

theorem perfect (t : Labels (P.V z) (P.E z) B C) (ht : (X.atlas hB z hz).Proper t L)
    (rule : PhysicalRule X.π W P.v B ε L p)
    (hf : P.UnitFlow D f) (hw : P.UnitFlow D w)
    (hint : ∀ i, ∀ x ∈ D, ∃ k : ℤ, f i x = k)
    (hb : ∀ i, ∀ x ∈ D, |f i x| ≤ (B:ℝ))
    (hs : ∀ i, ∀ x ∈ D, x ∈ P.legal i → ε ≤ w i x ∧ w i x ≤ 1-ε)
    (hW : ∀ i, ∀ x ∈ D, W i x = f i x - w i x)
    (he : ∀ i, ∀ x ∈ D, ∀ h : H, W (h • i) (sym.move h (.inl (P.src i)) x) = W i x) :
    (P.graph z).Perfect (fun e => (X.atlas hB z hz).roundFlow t L p (P.flow z f) e = 1) := by
  let A := X.atlas hB z hz
  have hfu (v : P.V z) : ∑ e ∈ A.star v, P.flow z f e = 1 := P.unit z (X.add _ hz) hf v
  have hwu (v : P.V z) : ∑ e ∈ A.star v, P.flow z w e = 1 := P.unit z (X.add _ hz) hw v
  have hc : A.Conserved (P.flow z f - P.flow z w) :=
    Atlas.conserved_of_sum_eq (P.bipartite z) (fun v => (hfu v).trans (hwu v).symm)
  have hr := (rule A t ht (P.flow z f) (P.flow z w)
    (fun e => ⟨hint _ _ (X.add _ hz _),hb _ _ (X.add _ hz _)⟩)
    (fun e => hs _ _ (X.add _ hz _) e.property) hc
    (X.realize hB hz hf hw hW he)).1
  exact (A.perfect_iff _).mpr (hr.perfect (P.bipartite z) hfu)

theorem compatible [Fintype H] {col : S ⊕ T → ℂ → Fin C} {port : I → ℂ → Fin B}
    (hcol : ∀ h : H, ∀ u x, x ∈ D → col (actTag h u) (sym.move h u x) = col u x)
    (hport : ∀ h : H, ∀ i x, x ∈ D → port (h • i) (sym.move h (.inl (P.src i)) x) = port i x)
    (hf : ∀ i, ∀ x ∈ D, ∀ h : H, f (h • i) (sym.move h (.inl (P.src i)) x) = f i x)
    (ht : ∀ u hu, (X.atlas hB u hu).Proper (P.labels u col port) L)
    (hL : B ≤ L) (hfit : ∀ j < Cover.J B d, core B L + (p j).w ≤ outer B L)
    (h : H) (b : Γ) (hz' : sym.g h z + (b:ℂ) ∈ D) (e : P.E z) :
    let z' := sym.g h z + (b:ℂ)
    (X.atlas hB z hz).roundFlow (P.labels z col port) L p (P.flow z f) e =
    (X.atlas hB z' hz').roundFlow (P.labels z' col port) L p (P.flow z' f)
      ((sym.iso z (X.add z hz) h b).edge e) := by
  apply (sym.iso z (X.add z hz) h b).roundFlow_eq (X.dist hB hz) (X.dist hB hz')
    (X.chart_eq hB hz h b hz') _ _ _ (ht _ hz) (ht _ hz') hL hfit e
  · intro x
    simp only [labels,sym.coord,sym.iso_vertex,hcol h _ _ (X.add z hz _)]
  · intro a
    simp only [labels,sym.coord,sym.iso_edge,hport h _ _ (X.add z hz _)]
  · intro a
    simp only [flow,sym.coord,sym.iso_edge,hf _ _ (X.add z hz _) h]

end Geometry
end Rounding.Pattern.Symmetry
