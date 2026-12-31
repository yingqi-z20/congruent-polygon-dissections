/- The changes of prototype and the interpretation of signs adapt
   ../../heptagon5/formal/Hepta/{Direct,Equation}.lean.
   See ../../heptagon5/formal/NOTICE and ../../heptagon5/formal/LICENSE. -/
module

public import Poly.DirectSixCases
public import Poly.DirectSixModes

@[expose] public section

/-! From direct placements as equalities of sets to normalized isometries.
Rebasing and renumbering keep all geometric hypotheses on the pieces. -/

noncomputable section
namespace Poly.DirectSix
open Hepta Complex Set Modes Endpoint

variable {n : ℕ}

theorem part_eq (D : Dissection n 6) (u : Fin 6 → Circle) (t : Fin 6 → ℂ)
    (hf : ∀ i z, D.f i z = (u i:ℂ) * z + t i) (i : Fin 6) :
    D.part i = shift (t i) (turn (u i) D.P) := by
  simp only [Dissection.part,shift,turn,image_image]
  apply image_congr
  intro z _
  rw [hf,add_comm]

private theorem reform (D : Dissection n 6) (a : Iso) (e : Equiv.Perm (Fin 6))
    (u : Fin 6 → Circle) (t : Fin 6 → ℂ)
    (h : ∀ i, D.part (e i) = shift (t i) (turn (u i) (a '' D.P))) :
    ∃ E : Dissection n 6, ∀ i z, E.f i z = (u i:ℂ) * z + t i := by
  let g (i) := (rotation (u i)).toIsometryEquiv.trans (IsometryEquiv.addLeft (t i))
  have hg (i) : g i '' (a '' D.P) = D.part (e i) := by
    simp only [h,shift,turn,image_image]
    rfl
  refine ⟨⟨a '' D.P,g,D.shape.image a,?_,?_,?_⟩,fun i z => ?_⟩
  · rw [← iso_int]
    exact D.thick.image _
  · simp_rw [hg]
    rw [e.surjective.iUnion_comp D.part]
    exact D.cover
  · intro i j hij
    rw [hg,hg]
    exact D.apart (e.injective.ne hij)
  · exact add_comm _ _

variable (hE : Exceptional n) (hT : Triangles) (c30 : Case30) (c60 : Case60)
  (D : Dissection n 6) (hn : 5≤n) (ho : Odd n) (h3 : ¬3∣n)

include hE hT c30 c60 hn ho h3

private theorem normalized_angles (u : Fin 6 → Circle) (t : Fin 6 → ℂ)
    (h0 : u 0 = 1) (hf : ∀ i z, D.f i z = (u i:ℂ) * z + t i) : False := by
  obtain ⟨h5,m,hm,h30,e,r,b,hr,he,hb,hx,h25,hs⟩ := angles hE hT D hn ho h3 u t h0 hf
  let v : Circle := ⟨r,by change r ∈ Metric.sphere (0:ℂ) 1; rw [Metric.mem_sphere,dist_zero_right,hr]⟩
  have hv (i) : u (e i) = yaw m (b i) * v := by
    apply Circle.ext
    rw [he,Circle.coe_mul,yaw_val,mul_comm]
  have ha (i) : D.part (e i) =
      shift (t (e i)) (turn (yaw m (b i)) ((rotation v).toIsometryEquiv '' D.P)) := by
    rw [part_eq D u t hf,hv,← turn_turn]
    rfl
  obtain ⟨E,hE'⟩ := reform D _ e _ _ ha
  exact normalized_impossible c30 c60 E hn ho h3 h5 hm h30 b (t ∘ e) hE' hb hx h25 hs

theorem direct_impossible (u : Fin 6 → Circle) (t : Fin 6 → ℂ)
    (hf : ∀ i z, D.f i z = (u i:ℂ) * z + t i) : False := by
  let v (i) := u i / u 0
  have h (i) : D.part i =
      shift (t i) (turn (v i) ((rotation (u 0)).toIsometryEquiv '' D.P)) := by
    rw [part_eq D u t hf]
    change _ = shift (t i) (turn (v i) (turn (u 0) D.P))
    rw [turn_turn,show v i * u 0 = u i from div_mul_cancel ..]
  obtain ⟨E,hE'⟩ := reform D _ (Equiv.refl _) v t h
  exact normalized_angles hE hT c30 c60 E hn ho h3 v t (by simp [v]) hE'

theorem no_direct_image (a : Iso) (u : Fin 6 → Circle) (t : Fin 6 → ℂ) :
    ¬ ∀ i, D.part i = shift (t i) (turn (u i) (a '' D.P)) := by
  intro h
  obtain ⟨E,hE'⟩ := reform D a (Equiv.refl _) u t h
  exact direct_impossible hE hT c30 c60 E hn ho h3 u t hE'

theorem no_direct (u : Fin 6 → Circle) (t : Fin 6 → ℂ) :
    ¬ ∀ i, D.part i = shift (t i) (turn (u i) D.P) := by
  have hid : (IsometryEquiv.refl ℂ) '' D.P = D.P := Set.image_id _
  simpa only [hid] using no_direct_image hE hT c30 c60 D hn ho h3 (IsometryEquiv.refl ℂ) u t

end Poly.DirectSix
