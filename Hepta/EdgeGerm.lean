module
public import Hepta.CornerMark

@[expose] public section
noncomputable section
namespace Hepta.Germ
open Complex
open scoped ComplexConjugate

open Filter Topology Set MeasureTheory

variable {p : ℂ} {L : Layout 7}

def along (w : Germ L p) (x : ℝ → ℂ) : Prop :=
  ∀ s : Set ℂ, IsClosed s → (∀ᶠ z in (w.U : Filter ℂ), z∈s) →
    ∃ r : ℝ, 0<r ∧ x r∈s

theorem path (L : Layout 7) {x : ℝ → ℂ} (ht : Tendsto x (𝓝[>] 0) (𝓝 p))
    (hx : ∀ᶠ r in 𝓝[>] 0, x r ∈ frame 7 1) :
    ∃ w : Germ L p, w.along x := by
  let F := (𝓝[>] (0:ℝ)).bind (fun r => 𝓝 (x r))
  let G := 𝓟 (frame 7 1) ⊓ ae volume
  have hF : F ≤ 𝓝 p := by
    intro s hs
    obtain ⟨v,hv,ho,hp⟩ := mem_nhds_iff.mp hs
    refine mem_bind.mpr ⟨x ⁻¹' v,ht (ho.mem_nhds hp),fun r hr => ?_⟩
    exact mem_of_superset (ho.mem_nhds hr) hv
  have hh : (F ⊓ G).NeBot := by
    apply inf_neBot_iff.mpr
    intro s hs t hu
    obtain ⟨V,hV,h⟩ := mem_bind.mp hs
    obtain ⟨r,hr,hr'⟩ := ((show ∀ᶠ r in 𝓝[>] (0:ℝ), r ∈ V from hV).and hx).exists
    obtain ⟨w⟩ := exists_germ L hr'
    have hw : (w.U : Filter ℂ) ≤ G := le_inf (le_principal_iff.mpr w.seed) w.area
    exact Filter.nonempty_of_mem (inter_mem (w.near (h r hr)) (hw hu))
  let U := Ultrafilter.of (F ⊓ G)
  have h : (U : Filter ℂ) ≤ F ⊓ G := Ultrafilter.of_le _
  have hf := h.trans inf_le_left
  have hg : (U : Filter ℂ) ≤ G := h.trans inf_le_right
  refine ⟨⟨U,hf.trans hF,hg.trans inf_le_right,le_principal_iff.mp (hg.trans inf_le_left)⟩,?_⟩
  intro s hs hm
  by_contra! hn
  have hc : sᶜ ∈ F := mem_bind.mpr ⟨Ioi 0,self_mem_nhdsWithin,
    fun r hr => hs.isOpen_compl.mem_nhds (hn r hr)⟩
  obtain ⟨z,hz,hnz⟩ := Filter.nonempty_of_mem (inter_mem (s:=s) hm (hf hc))
  exact hnz hz

theorem corner (L : Layout 7) {ρ : ℂ} (h : Q42.Compass ρ) (hp : p^7=1) :
    ∃ w : Germ L p, w.along (fun r => p*(1+r*(ρ^6-1))) := by
  apply path
  · have ht : Continuous (fun r : ℝ => p*(1+r*(ρ^6-1))) := by fun_prop
    simpa using (ht.continuousAt (x:=0)).tendsto.mono_left
      (nhdsWithin_le_nhds (s:=Ioi 0))
  have h₀ : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  filter_upwards [eventually_mem_nhdsWithin,h₀.eventually_lt_const (by norm_num : (0:ℝ)<1)]
    with r hr hr'
  apply (Q42.spin_frame hp).mpr
  rw [← Complex.real_smul]
  apply (convex_convexHull ℝ (crown 7 1)).add_smul_sub_mem
  · exact subset_convexHull ℝ _ (show (1:ℂ)^7=1^7 from rfl)
  · exact subset_convexHull ℝ _ (h.seventh.pow_eq_one.trans (one_pow _).symm)
  exact ⟨le_of_lt hr,hr'.le⟩

end Hepta.Germ

