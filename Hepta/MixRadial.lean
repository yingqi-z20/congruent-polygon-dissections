module
public import Hepta.MixLower

@[expose] public section
noncomputable section
namespace Hepta
open Filter Set MeasureTheory Topology

theorem Germ.in_part (L : Layout 7) {p : ℂ} (i : Fin 5) (hp : p ∈ L.part i) :
    ∃ w : Germ L p, w.piece (L.f i).symm := by
  let A := L.part i
  have hc : p ∈ closure (interior A) := by
    obtain ⟨K,_,hk,hu⟩ := L.region i
    obtain ⟨C,hc,he⟩ := mem_sUnion.mp (hu ▸ hp : p∈⋃₀ K)
    have h := (hk C hc).body
    have he' : C ⊆ A := by unfold A;rw [hu];exact subset_sUnion_of_mem hc
    apply closure_mono (interior_mono he')
    rw [h.convex.closure_interior_eq_closure_of_nonempty_interior h.thick]
    exact subset_closure he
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
  have hA : ∀ᶠ x in (Ultrafilter.of F : Filter ℂ), x ∈ A :=
    (show ∀ᶠ x in (Ultrafilter.of F : Filter ℂ), x ∈ interior A from
      (hb.trans inf_le_right) (mem_principal_self _)).mono fun _ hx => interior_subset hx
  let w : Germ L p := ⟨Ultrafilter.of F,hb.trans inf_le_left,h.trans inf_le_right,
    hA.mono (fun _ hx => L.sub i hx)⟩
  exact ⟨w,(w.label (IsometryEquiv.refl ℂ) i).mpr hA⟩

namespace Mirror.Hub
open Mix Gap
variable (M : Hub) {z : ℂ}

theorem point_germ (hz : z∈M.L.P) :
    ∃ (p : ℂ) (w : Germ M.L p) (g : Iso), g p=z ∧ M.q w g 1 false=1 := by
  obtain ⟨w,hw⟩ := Germ.in_part M.L 0 (show M.L.f 0 z∈M.L.part 0 from ⟨z,hz,rfl⟩)
  exact ⟨_,w,(M.L.f 0).symm,IsometryEquiv.symm_apply_apply _ _,(M.q_pos _ _).mpr hw⟩

theorem radial {F : ℕ} (hn : ¬M.E F 0) (hz : z∈M.L.P) (d : Circle) :
    ∃ t : ℝ, 0<t ∧ t<F/224 ∧ (M.c:ℂ)+(d:ℂ)*tick t*z ∈ Hepta.frame 7 1 := by
  obtain ⟨p,w,g,rfl,he⟩ := M.point_germ hz
  obtain ⟨t,ht,hu,ho⟩ := M.dense w g hn (M.forks w g 1 he).1 d
  exact ⟨t,ht,hu,by simpa only [Circle.coe_mul] using M.hit w g (d*tick t) (by omega)⟩

end Mirror.Hub
end Hepta

