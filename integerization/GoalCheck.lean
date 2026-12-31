import Rounding

/-! Independent restatement of the graph lemma with all bounds and
the signed and absolute series visible. Also check the matching and
dissection outputs in the language of the original problem. -/

open Rounding MeasureTheory
open scoped Classical
noncomputable section
namespace GoalCheck

theorem integerize {V E I : Type} (G : Graph V E) (d B k : ℕ)
    (M ε : ℝ) (hd : 2 ≤ d) (hB : 1 ≤ B) (hε : 0 < ε) (π : V → Fin d → ℤ)
    (degree : ∀ x, {e | G.src e = x ∨ G.dst e = x}.encard ≤ B)
    (onto : ∀ x z, ∃ y, (∃ n, G.Link x y n) ∧ π y = z)
    (fiber : ∀ x z, {y | (∃ n, G.Link x y n) ∧ π y = z}.encard ≤ B)
    (span : ∀ e i, |π (G.dst e) i - π (G.src e) i| ≤ (B:ℤ))
    (short : ∀ x y, (∃ n, G.Link x y n) → (∀ i, |π y i - π x i| ≤ 1) → G.Link x y B)
    (f : E → ℤ) (g : E → ℝ) (hf : ∀ e, |f e| ≤ (B:ℤ))
    (hg : ∀ e, ε ≤ g e ∧ g e ≤ 1-ε)
    (p : I → List (E × Bool)) (a : I → ℝ)
    (hc : ∀ i, (∃ x, G.Trip x x (p i)) ∧ (p i).length ≤ k)
    (hz : ∀ e, HasSum (fun i => a i *
      (((p i).count (e,true) : ℝ) - (p i).count (e,false))) ((f e:ℝ) - g e))
    (hm : ∀ e, ∃ m : ℝ, HasSum (fun i => |a i| *
      (((p i).count (e,true) + (p i).count (e,false) : ℕ) : ℝ)) m ∧ m ≤ M) :
    ∃ F : E → ℤ, (∀ e, F e = 0 ∨ F e = 1) ∧ ∀ v,
      (∑ᶠ e, ((if G.src e = v then F e else 0) - (if G.dst e = v then F e else 0))) =
      (∑ᶠ e, ((if G.src e = v then f e else 0) - (if G.dst e = v then f e else 0))) := by
  have X : G.GridBound π B :=
    ⟨hB,degree,onto,fiber,fun e => mem_box.mpr (span e),
      fun x y h h' => short x y h (by simpa using h')⟩
  have hh : G.CircuitSum k M ((fun e => (f e:ℝ))-g) := ⟨I,p,a,hc,hz,hm⟩
  obtain ⟨F,hF,he⟩ := X.integerize hd hε hf hg hh
  exact ⟨F,hF,congrFun he⟩

variable {Γ : AddSubgroup ℂ} {I S T H : Type} [Group H]
    [MulAction H I] [MulAction H S] [MulAction H T] [Module.Finite ℤ Γ]
    [Fintype H] [Fintype I] [Fintype S] [Fintype T]
    {D : Set ℂ} {P : Pattern Γ I S T} {d : ℕ} {w : I → ℂ → ℝ}

theorem matching (s : P.Symmetry H D) (h : s.Hypotheses d) (hD : OffLines D)
    (ha : ∀ i j : I, ∃ g : H, g • i = j)
    (hb : ∃ R : ℝ, ∀ u x, x ∈ P.layer u → ‖x‖ ≤ R)
    (hl : ∀ u, Piecewise D (fun x => x ∈ P.layer u))
    (hw : s.Witness) (hr : Pattern.Symmetry.Weights P D w) :
    ∃ U ⊆ D, OffLines U ∧ Dense U ∧ (∀ᵐ x ∂volume, x ∈ U) ∧ ∃ m : I → ℂ → Prop,
      (∀ i x, x ∈ U → m i x → x ∈ P.legal i) ∧
      (∀ a, ∀ x ∈ P.source a ∩ U, ∃! i, P.src i = a ∧ m i x) ∧
      (∀ b, ∀ y ∈ P.target b ∩ U, ∃! i, P.dst i = b ∧ m i (y - (P.v i:ℂ))) ∧
      (∀ g : H, ∀ i x, x ∈ U → (m (g • i) (s.move g (.inl (P.src i)) x) ↔ m i x)) ∧
      ∀ i, Piecewise U (m i) := by
  obtain ⟨U,hu,hd,hv,hlines,_,_,m,hm,he,hp⟩ := s.exact_balance h ha hb hl hw hr
  exact ⟨U,hu,hlines hD,hd,hv,m,hm.legal,hm.outgoing,hm.incoming,he,hp⟩

theorem shape {A : Set ℂ} {k : ℕ} (h : Tiling.Dissects A k) :
    ∃ (Q : Set ℂ) (e : Fin k → ℂ ≃ᵢ ℂ), (interior Q).Nonempty ∧
      (∃ K : Set (Set ℂ), K.Finite ∧
        (∀ C ∈ K, (∃ V : Set ℂ, V.Finite ∧ C = convexHull ℝ V) ∧ (interior C).Nonempty) ∧
        Q = ⋃₀ K) ∧ (⋃ i, e i '' Q) = A ∧
      Pairwise fun i j => Disjoint (interior (e i '' Q)) (interior (e j '' Q)) := by
  obtain ⟨Q,e,hq,ht⟩ := h
  exact ⟨Q,e,hq,ht.polygons,ht.cover,ht.disjoint⟩

#print axioms integerize
#print axioms matching
#print axioms shape
#print axioms Rounding.schedule_eventually
#print axioms Rounding.lemma_E
#print axioms Rounding.lemma_E_global
#print axioms Rounding.lemma_E_local
#print axioms Rounding.Coordinates.input_bounds
#print axioms Rounding.Coordinates.output_perfect
#print axioms Rounding.lattice_projection
#print axioms Rounding.Lattice.uniform
#print axioms Rounding.Charts.thick_box
#print axioms Rounding.Charts.thick_rectangle
#print axioms Rounding.Atlas.large_net
#print axioms Rounding.Pattern.Symmetry.Geometry.pathData_finite
#print axioms Rounding.Pattern.Symmetry.Geometry.pathData_piecewise
#print axioms Rounding.Generate.polynomial
#print axioms Rounding.OffLines.displacements
#print axioms Rounding.Haar.finite_average_metrizable
#print axioms Rounding.Graph.balance
#print axioms Rounding.Pattern.Symmetry.Representatives.signed_flow
#print axioms Rounding.Pattern.Symmetry.exact_balance
#print axioms Rounding.Pattern.Symmetry.exact_dissection
#print axioms Rounding.Pattern.Symmetry.exact_physical
#print axioms Rounding.Pattern.Symmetry.exact_parent

end GoalCheck
