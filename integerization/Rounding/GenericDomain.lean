module

public import Rounding.PairCertificate
public import Rounding.GeneralPosition

@[expose] public section
/-! Discard the countably many exceptional cosets and their translates.
Both encodings of a signed certificate restrict to this smaller domain. -/
noncomputable section
namespace Rounding
open MeasureTheory Set
open scoped Classical
variable {Γ : AddSubgroup ℂ} {I S T H J : Type} [Group H]
    [MulAction H I] [MulAction H S] [MulAction H T]
    {D U : Set ℂ} {P : Pattern Γ I S T} {sym : P.Symmetry H D}
    {d : ℕ} {f w : I → ℂ → ℝ}

theorem countable_group (Γ : AddSubgroup ℂ) [Module.Finite ℤ Γ] : Countable Γ := by
  obtain ⟨n,v,hv⟩ := Module.Finite.exists_fin (R := ℤ) (M := Γ)
  have hs : Function.Surjective (fun c : Fin n → ℤ => ∑ i, c i • v i) := by
    intro x
    exact (Submodule.mem_span_range_iff_exists_fun ℤ (v := v)).mp (hv.symm ▸ Submodule.mem_top)
  exact hs.countable

namespace Pattern.Symmetry

theorem regular [Countable S] [Countable T] [Countable Γ] [Countable H] (sym : P.Symmetry H D)
    (hD : ∀ᵐ x ∂volume, x ∈ D) (hact : Function.Injective sym.g) :
    ∃ U ⊆ D, (∀ᵐ x ∂volume, x ∈ U) ∧ (OffLines D → OffLines U) ∧
      (∀ h x, sym.g h x ∈ U ↔ x ∈ U) ∧
      (∀ x ∈ U, ∀ a : Γ, x + (a:ℂ) ∈ U) ∧
      (∀ x ∈ U, ∀ h, x - sym.g h x ∈ Γ → h = 1) ∧
      (∀ x ∈ U, ∀ u, ∀ h, sym.g h (x + sym.p u) = x + sym.p u → h = 1) := by
  let good (x : ℂ) := x ∈ D ∧ (∀ h, x - sym.g h x ∈ Γ → h = 1) ∧
    ∀ u, ∀ h, sym.g h (x + sym.p u) = x + sym.p u → h = 1
  have hfree : OffLines {x | ∀ h, x - sym.g h x ∈ Γ → h = 1} := by
    let A (j : H) := (sym.g j).toLinearEquiv.toLinearMap.toAffineMap
    refine (OffLines.displacements A Γ).mono ?_
    intro x h j hj
    apply hact
    have he : (A j).linear = LinearMap.id := by
      by_contra hn
      exact h j hn hj
    rw [map_one]
    exact LinearIsometryEquiv.ext fun t => LinearMap.congr_fun he t
  have hphys : OffLines {x | ∀ u, ∀ h, sym.g h (x + sym.p u) = x + sym.p u → h = 1} := by
    apply OffLines.all
    intro u
    refine (hfree.translate (sym.p u)).mono ?_
    intro x hx h he
    apply hx h
    rw [he,sub_self]
    exact Γ.zero_mem
  have hg : ∀ᵐ x ∂volume, good x := hD.and (hfree.ae.and hphys.ae)
  let E := {x : ℂ | ∀ h, ∀ a : Γ, good (sym.g h x + (a:ℂ))}
  have hae : ∀ᵐ x ∂volume, x ∈ E := by
    refine ae_all_iff.mpr fun h => ae_all_iff.mpr fun a => ?_
    have ht := (measurePreserving_add_right volume (a:ℂ)).quasiMeasurePreserving.ae hg
    exact (affine_quasiMeasurePreserving (sym.g h).toLinearEquiv.toAffineEquiv).ae ht
  have hlines (hd : OffLines D) : OffLines E := by
    have h0 : OffLines {x | good x} := hd.inter (hfree.inter hphys)
    apply OffLines.all
    intro h
    apply OffLines.all
    intro a
    exact (h0.translate (a:ℂ)).pull (sym.g h).toLinearEquiv.toAffineEquiv
  have hsub (x : ℂ) (hx : x ∈ E) : good x := by simpa using hx 1 0
  have stable (h : H) {x : ℂ} (hx : x ∈ E) : sym.g h x ∈ E := by
    intro k a
    rw [← sym.g_mul]
    exact hx _ _
  refine ⟨E,fun x hx => (hsub x hx).1,hae,hlines,?_,?_,fun x hx => (hsub x hx).2.1,
    fun x hx => (hsub x hx).2.2⟩
  · intro h x
    exact ⟨fun hx => by simpa [← sym.g_mul] using stable h⁻¹ hx,stable h⟩
  · intro x hx a h b
    rw [map_add (sym.g h),add_assoc]
    simpa only [AddSubgroup.coe_add,sym.coe_rot] using hx h (sym.rot h a + b)

def restrict (sym : P.Symmetry H D) (hu : U ⊆ D)
    (hs : ∀ h x, sym.g h x ∈ U ↔ x ∈ U) (ha : ∀ x ∈ U, ∀ a : Γ, x + (a:ℂ) ∈ U) : P.Symmetry H U where
  g := sym.g
  p := sym.p
  δ := sym.δ
  delta := sym.delta
  translated h u x := by
    rw [← hs h x]
    refine ⟨fun hx => ?_,fun hx => ha _ hx _⟩
    simpa using ha _ hx (-sym.δ h u)
  preserve := sym.preserve
  stable := hs
  src := sym.src
  dst := sym.dst
  v := sym.v
  source h s x hx := sym.source h s x (hu hx)
  target h t x hx := sym.target h t x (hu hx)
  legal h i x hx := sym.legal h i x (hu hx)

def Representatives.restrict (A : sym.Representatives J) (hu : U ⊆ D)
    (hs : ∀ h x, sym.g h x ∈ U ↔ x ∈ U) (ha : ∀ x ∈ U, ∀ a : Γ, x + (a:ℂ) ∈ U) :
    (sym.restrict hu hs ha).Representatives J where
  s := A.s
  t := A.t
  motion := A.motion
  b := A.b
  U := A.U
  tests j := (A.tests j).mono hu
  ends j x hx := A.ends j x (hu hx)
  out s x hx := A.out s x (hu hx)
  inp t y hy := A.inp t y (hu hy)

variable [Fintype I]

theorem unit_mono (A : P.UnitFlow D f) (hu : U ⊆ D) : P.UnitFlow U f where
  illegal i x hx := A.illegal i x (hu hx)
  source s x hx := A.source s x (hu hx)
  target t y hy := A.target t y (hu hy)

theorem Certificate.mono (A : sym.Certificate f w) (hu : U ⊆ D)
    (hs : ∀ h x, sym.g h x ∈ U ↔ x ∈ U) (ha : ∀ x ∈ U, ∀ a : Γ, x + (a:ℂ) ∈ U) :
    (sym.restrict hu hs ha).Certificate f w where
  layers u := (A.layers u).mono hu
  legal i := (A.legal i).mono hu
  signed := unit_mono A.signed hu
  real := unit_mono A.real hu
  signed_tests i := (A.signed_tests i).mono hu
  real_tests i := (A.real_tests i).mono hu
  integer i x hx := A.integer i x (hu hx)
  invariant i x hx := A.invariant i x (hu hx)
  strict i x hx := A.strict i x (hu hx)

end Pattern.Symmetry
end Rounding
