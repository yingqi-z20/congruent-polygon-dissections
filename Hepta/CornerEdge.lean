module
public import Hepta.EdgeGerm

@[expose] public section
noncomputable section
namespace Hepta.Q42
open Complex
open scoped ComplexConjugate

open Set
variable {ρ x y : ℂ}

open Filter Topology
variable {B : Set ℂ} {L : Layout 7} {u t p : ℂ}

theorem closed_position (hb : IsClosed B) (hu : ‖u‖=1) (t : ℂ) :
    IsClosed ((fun z => t+u*z) '' B) := by
  have hi : Isometry (fun z => t+u*z) := by
    apply Isometry.of_dist_eq
    intro a b
    rw [dist_eq_norm,add_sub_add_left_eq_sub,← mul_sub,norm_mul,hu,one_mul,dist_eq_norm]
  exact hi.isClosedEmbedding.isClosedMap _ hb

theorem mark_position (hb : IsClosed B) (hu : ‖u‖=1) (hp : p^7=1)
    (hf : ∀ w∈B, t+u*w∈frame 7 1)
    {z : Germ L p} (hz : z.along (fun r => p*(1+r*(ρ^6-1))))
    (hc : ∀ᶠ q in (z.U : Filter ℂ), ∃ w∈B, t+u*w=q) :
    ∃ w, Mark ρ B (u/p) w ∧ t+u*w=p := by
  have hs := closed_position hb hu t
  have ht : Filter.Tendsto (fun q => q) (z.U : Filter ℂ) (𝓝 p) :=
    Filter.tendsto_id.mono_left z.near
  obtain ⟨w,hw,he⟩ := hs.mem_of_tendsto ht hc
  obtain ⟨r,hr,y,hy,hm⟩ := hz _ hs hc
  exact ⟨w,Mark.of_ray hp hu hw he hf hr hy hm,he⟩

def Corners (L : Layout 7) (B : Set ℂ) {ι : Type} (U T : ι → ℂ) :=
  ∀ (p : ℂ), p^7=1 → ∀ z : Germ L p,
    ∃ i, ∀ᶠ q in (z.U : Filter ℂ), ∃ w∈B, T i+U i*w=q

namespace Compass
variable (h : Compass ρ) {ι : Type} {U T : ι → ℂ}
include h

theorem marks (hb : IsClosed B) (hu : ∀ i, ‖U i‖=1)
    (hf : ∀ i w, w∈B → T i+U i*w∈frame 7 1) (hc : Corners L B U T) (i : Fin 7) :
    ∃ a w, Mark ρ B (U a/ρ^(6*i.val)) w ∧ T a+U a*w=ρ^(6*i.val) := by
  obtain ⟨z,hz⟩ := Germ.corner L h (h.corner i.val)
  obtain ⟨a,ha⟩ := hc _ (h.corner i.val) z
  exact ⟨a,mark_position hb (hu _) (h.corner _) (hf a) hz ha⟩

end Compass
end Hepta.Q42

