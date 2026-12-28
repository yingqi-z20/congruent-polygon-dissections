module
public import Hepta.SieveStrand
public import Hepta.Germ

@[expose] public section
noncomputable section
namespace Hepta.Germ
open Complex Jet
open scoped ComplexConjugate

open Set Filter Topology
variable {L : Layout 7} {p : ℂ} (w : Germ L p)

theorem view_iff (v : View) (g : Iso) :
    w.piece (g.trans (viewIso v).symm) ↔ ∀ᶠ x in (w.U : Filter ℂ), g x ∈ view v L.P := by
  rw [← viewIso_image]
  have he (x) : (viewIso v).symm (g x) ∈ L.P ↔ g x ∈ viewIso v '' L.P := by
    exact ⟨fun h => ⟨_,h,(viewIso v).apply_symm_apply _⟩,
      by rintro ⟨z,hz,e⟩; rw [← e,IsometryEquiv.symm_apply_apply]; exact hz⟩
  simp only [piece,IsometryEquiv.trans_apply,he]

/-- Probe a finite set of views simultaneously, including when the
original seed lies on a seam. -/
theorem probe_views {J : Type} [Fintype J] (V : J → View) (z : ℂ) {d e : ℂ}
    (he : (e/d).im ≠ 0) :
    ∃ g : Iso, ∀ j, w.piece (g.trans (viewIso (V j)).symm) ↔ Touch (view (V j) L.P) z d e := by
  let P (j : J) := view (V j) L.P
  have ha : ∀ᶠ x in probe z d e, ∀ j,
      (Touch (P j) z d e → x ∈ interior (P j)) ∧ (x ∈ P j → Touch (P j) z d e) := by
    rw [eventually_all]
    intro j
    by_cases h : Touch (P j) z d e
    · exact ((L.shape.viewed _).inside he h).mono fun _ hx => ⟨fun _ => hx,fun _ => h⟩
    have hn : ∀ᶠ x in probe z d e, x ∉ P j := not_not.mp h
    exact hn.mono fun _ hx => ⟨fun h' => (h h').elim,fun h' => (hx h').elim⟩
  obtain ⟨x,hx⟩ := ha.exists
  let g := IsometryEquiv.addLeft (x-p)
  have hg : g p = x := sub_add_cancel _ _
  refine ⟨g,fun j => ?_⟩
  rw [w.view_iff]
  have ht : Tendsto g (w.U : Filter ℂ) (𝓝 x) := hg ▸ g.continuous.continuousAt.mono_left w.near
  exact ⟨fun h => (hx j).2 ((L.shape.viewed _).closed.mem_of_tendsto ht h),
    fun h => ht (mem_interior_iff_mem_nhds.mp ((hx j).1 h))⟩

end Hepta.Germ

