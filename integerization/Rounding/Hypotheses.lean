module

public import Rounding.GenericDomain
public import Rounding.CyclotomicDense
public import Rounding.PolygonTests

@[expose] public section
/-! Geometric hypotheses in the language of the original criterion. -/
noncomputable section
namespace Rounding
open MeasureTheory Set
open scoped Classical
variable {Γ : AddSubgroup ℂ} {I S T H J : Type} [Group H]
    [MulAction H I] [MulAction H S] [MulAction H T]
    {D U : Set ℂ} {P : Pattern Γ I S T} {sym : P.Symmetry H D}
    {d : ℕ} {f w : I → ℂ → ℝ}

namespace Pattern

/-- One length bound works on all coordinate classes after any finite
list of displacements has been prescribed. -/
def BoundedPaths (P : Pattern Γ I S T) (D : Set ℂ) : Prop :=
  ∀ Δ : Finset Γ, ∃ k, ∀ z ∈ D, ∀ x y : P.V z, y.val.2 - x.val.2 ∈ Δ →
    (P.graph z).Link x y k

theorem BoundedPaths.cost (h : P.BoundedPaths D) :
    ∃ K : Γ → ℕ, ∀ z ∈ D, ∀ x y : P.V z, (P.graph z).Link x y (K (y.val.2 - x.val.2)) := by
  choose K hk using fun a => h {a}
  exact ⟨K,fun z hz x y => hk _ z hz x y (Finset.mem_singleton_self _)⟩

theorem BoundedPaths.of_cost (K : Γ → ℕ)
    (h : ∀ z ∈ D, ∀ x y : P.V z, (P.graph z).Link x y (K (y.val.2 - x.val.2))) :
    P.BoundedPaths D :=
  fun Δ => ⟨Δ.sup K,fun z hz x y hΔ => (h z hz x y).mono (Finset.le_sup hΔ)⟩

/-- A fundamental domain in any one layer suffices. The period span
is not required to be saturated. -/
def PeriodCover (P : Pattern Γ I S T) (D : Set ℂ) : Prop :=
  ∃ a b : Γ, LinearIndependent ℝ ![(a:ℂ),(b:ℂ)] ∧
    ∀ z ∈ D, ∃ m n : ℤ, ∃ u, z + ((m • a + n • b : Γ):ℂ) ∈ P.layer u

theorem PeriodCover.of_domain (a b : Γ) (hab : LinearIndependent ℝ ![(a:ℂ),(b:ℂ)])
    (F : Set ℂ) (u : S ⊕ T) (hf : F ∩ D ⊆ P.layer u)
    (hc : ∀ z ∈ D, ∃ m n : ℤ, z + (m • (a:ℂ) + n • (b:ℂ)) ∈ F)
    (hd : ∀ z ∈ D, ∀ v : Γ, z + (v : ℂ) ∈ D) :
    P.PeriodCover D := by
  refine ⟨a,b,hab,?_⟩
  intro z hz
  obtain ⟨m,n,hm⟩ := hc z hz
  exact ⟨m,n,u,hf ⟨by simpa using hm,hd _ hz _⟩⟩

namespace Symmetry

structure Hypotheses (sym : P.Symmetry H D) (d : ℕ) : Prop where
  dimension : 2 ≤ d
  rank : Module.finrank ℤ Γ = d + 2
  dense : Dense (Γ : Set ℂ)
  generic : ∀ᵐ x ∂volume, x ∈ D
  faithful : Function.Injective sym.g
  cover : P.PeriodCover D
  paths : P.BoundedPaths D

/-- For scaled roots of unity the rank and density are theorems. -/
theorem Hypotheses.cyclotomic {n : ℕ} {ζ s : ℂ}
    {P : Pattern (cyclotomicGroup s ζ) I S T} (sym : P.Symmetry H D)
    (hn : 0 < n) (hζ : IsPrimitiveRoot ζ n) (hs : s ≠ 0) (hr : 4 ≤ n.totient)
    (hD : ∀ᵐ x ∂volume, x ∈ D) (ha : Function.Injective sym.g)
    (hc : P.PeriodCover D) (hp : P.BoundedPaths D) :
    sym.Hypotheses (n.totient - 2) :=
  ⟨by omega,by rw [cyclotomic_rank hn hζ hs]; omega,
    cyclotomic_dense hn hζ hs hr,hD,ha,hc,hp⟩

variable [Module.Finite ℤ Γ] [Fintype H]

theorem Hypotheses.geometry [Countable S] [Countable T] (h : sym.Hypotheses d)
    (hb : ∃ R : ℝ, ∀ u x, x ∈ P.layer u → ‖x‖ ≤ R) :
    ∃ (U : Set ℂ) (hu : U ⊆ D), (∀ᵐ x ∂volume, x ∈ U) ∧ (OffLines D → OffLines U) ∧
      ∃ (hs : ∀ h x, sym.g h x ∈ U ↔ x ∈ U) (ha : ∀ x ∈ U, ∀ a : Γ, x + (a:ℂ) ∈ U),
        Nonempty ((sym.restrict hu hs ha).Geometry d) := by
  let _ := countable_group Γ
  obtain ⟨U,hu,hae,hlines,hs,had,hfree,hphys⟩ := sym.regular h.generic h.faithful
  obtain ⟨a,b,hab,hc⟩ := h.cover
  obtain ⟨π,hπ,ha,hb',hf⟩ := lattice_projection Γ h.rank a b hab
  obtain ⟨K,hK⟩ := h.paths.cost
  obtain ⟨R,hr⟩ := hb
  refine ⟨U,hu,hae,hlines,hs,had,⟨⟨π,hπ,hf,periods_facts π hf ha hb' hab,had,hfree,hphys,R,hr,?_,K,
    fun z hz => hK z (hu hz)⟩⟩⟩
  intro z hz
  obtain ⟨m,n,u,hx⟩ := hc z (hu hz)
  exact ⟨_,by rw [map_add,map_zsmul,map_zsmul,ha,hb',smul_zero,smul_zero,zero_add],u,hx⟩

end Symmetry

theorem layer_polygons (hs : ∀ s, Tiling.Polygons (P.source s))
    (ht : ∀ t, Tiling.Polygons (P.target t)) (u : S ⊕ T) : Tiling.Polygons (P.layer u) := by
  cases u with
  | inl s => exact hs s
  | inr t => exact ht t

theorem layer_bound [Finite S] [Finite T] (hs : ∀ s, Tiling.Polygons (P.source s))
    (ht : ∀ t, Tiling.Polygons (P.target t)) :
    ∃ R : ℝ, ∀ u x, x ∈ P.layer u → ‖x‖ ≤ R := by
  obtain ⟨R,hR⟩ := (isCompact_iUnion (fun u => (layer_polygons hs ht u).compact)).isBounded.exists_norm_le
  exact ⟨R,fun u x hx => hR x (mem_iUnion.mpr ⟨u,hx⟩)⟩

end Pattern
end Rounding
