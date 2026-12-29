module
public import Hepta.Centroid

/-! A single generic perturbation for a seed point and all its images. -/
@[expose] public section
noncomputable section
namespace Hepta
open Filter Set MeasureTheory Topology

/-- Boolean states of the prototype and mother polygon near a seed.
The same decision is used every time a transformed point reappears.
Even a seed on a vertex has a decision pointing into the mother polygon. -/
structure Germ (L : Layout 7) (p : ℂ) where
  U : Ultrafilter ℂ
  near : (U : Filter ℂ) ≤ 𝓝 p
  area : (U : Filter ℂ) ≤ ae volume
  seed : ∀ᶠ x in (U : Filter ℂ), x ∈ frame 7 1

namespace Germ
variable {L : Layout 7} {p : ℂ}

theorem exists_germ (L : Layout 7) (hp : p ∈ frame 7 1) : Nonempty (Germ L p) := by
  let A := frame 7 1
  have hc : p ∈ closure (interior A) := by
    have hv : Convex ℝ A := convex_convexHull ℝ _
    rw [hv.closure_interior_eq_closure_of_nonempty_interior L.full]
    exact subset_closure hp
  let F := (𝓝 p ⊓ 𝓟 (interior A)) ⊓ ae volume
  have hF : F.NeBot := by
    apply inf_neBot_iff.mpr
    intro s hs t ht
    obtain ⟨b,hb,c,hc',rfl⟩ := mem_inf_iff.mp hs
    obtain ⟨o,hob,ho,hop⟩ := mem_nhds_iff.mp hb
    have hpos := (ho.inter isOpen_interior).measure_pos volume (mem_closure_iff.mp hc o ho hop)
    by_contra hn
    have hm : o ∩ interior A ⊆ tᶜ :=
      fun x hx hxt => hn ⟨x,⟨hob hx.1,mem_principal.mp hc' hx.2⟩,hxt⟩
    exact hpos.ne' (measure_mono_null hm (mem_ae_iff.mp ht))
  have h := Ultrafilter.of_le F
  have hb : (Ultrafilter.of F : Filter ℂ) ≤ 𝓝 p ⊓ 𝓟 (interior A) := h.trans inf_le_left
  refine ⟨⟨Ultrafilter.of F,hb.trans inf_le_left,h.trans inf_le_right,?_⟩⟩
  exact (show ∀ᶠ x in (Ultrafilter.of F : Filter ℂ), x ∈ interior A from
    (hb.trans inf_le_right) (mem_principal_self _)).mono fun _ hx => interior_subset hx

variable (w : Germ L p)

def mother (g : Iso) := ∀ᶠ x in (w.U : Filter ℂ), g x ∈ frame 7 1
def piece (g : Iso) := ∀ᶠ x in (w.U : Filter ℂ), g x ∈ L.P

theorem root : w.mother (IsometryEquiv.refl ℂ) := w.seed

theorem symm (g t : Iso) (h : ∀ z, t z ∈ frame 7 1 ↔ z ∈ frame 7 1) :
    w.mother (g.trans t) ↔ w.mother g := by simp [mother,h]

theorem in_of (g : Iso) (h : g p ∈ interior (frame 7 1)) : w.mother g :=
  w.near (g.continuous.continuousAt (mem_interior_iff_mem_nhds.mp h))

theorem weak (g : Iso) (h : w.mother g) : g p ∈ frame 7 1 := by
  have hc : IsClosed (frame 7 1) := by
    rw [← L.cover]
    exact isClosed_iUnion_of_finite fun i => (L.region i).closed
  exact hc.mem_of_tendsto (g.continuous.continuousAt.mono_left w.near) h

theorem label (g : Iso) (i : Fin 5) :
    w.piece (g.trans (L.f i).symm) ↔ ∀ᶠ x in (w.U : Filter ℂ), g x ∈ L.part i := by
  have he (x) : (L.f i).symm (g x) ∈ L.P ↔ g x ∈ L.part i := by
    exact ⟨fun h => ⟨_,h,(L.f i).apply_symm_apply _⟩,
      by rintro ⟨z,hz,e⟩; rw [← e,IsometryEquiv.symm_apply_apply]; exact hz⟩
  simp only [piece,IsometryEquiv.trans_apply,he]

theorem coverage (g : Iso) : w.mother g ↔ ∃ i, w.piece (g.trans (L.f i).symm) := by
  simp only [w.label,← Ultrafilter.eventually_exists_iff,mother,← L.cover,mem_iUnion]
  rfl

theorem image (g : Iso) (hv : w.piece g) (i) : w.mother (g.trans (L.f i)) :=
  hv.mono fun _ hx => L.sub i ⟨_,hx,rfl⟩

theorem interior_label (g : Iso) (i) (h : w.piece (g.trans (L.f i).symm)) :
    ∀ᶠ x in (w.U : Filter ℂ), g x ∈ interior (L.part i) := by
  have ha : ∀ᵐ x ∂volume, x ∉ L.part i \ interior (L.part i) := by
    simp only [ae_iff,not_not]
    exact (L.region i).seams
  have hb := (Layout.plane_volume g).quasiMeasurePreserving.ae ha
  exact ((w.label g i |>.mp h).and (hb.filter_mono w.area)).mono fun _ hx =>
    by_contra fun he => hx.2 ⟨hx.1,he⟩

theorem unique (g : Iso) {i j} (h : w.piece (g.trans (L.f i).symm))
    (k : w.piece (g.trans (L.f j).symm)) : i = j := by
  obtain ⟨x,hx,hx'⟩ := ((w.interior_label g i h).and (w.interior_label g j k)).exists
  exact of_not_not fun e => disjoint_left.mp (L.apart e) hx hx'

end Germ
end Hepta

