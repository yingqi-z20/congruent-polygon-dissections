module

public import Poly.AreaMeasure

@[expose] public section

/-! A directional jump of a convex polygon is supported on its supplied
vertices. Two successive supporting-line cuts first isolate an edge, then
one of its endpoints. -/

noncomputable section
namespace Poly.Area
open Hepta Complex Set MeasureTheory Filter Diam

variable {V : Set ℂ} {d z : ℂ}

private theorem cut_endpoint (hd : d ≠ 0) (h : z ∈ convexHull ℝ V)
    (hV : ∀ x ∈ V, height d x = height d z)
    (hno : ¬ Ray (convexHull ℝ V) z d) : z ∈ V := by
  let f := height (d*I)
  have hf : f d = -1 := by
    change (d/(d*I)).im = -1
    rw [div_mul_eq_div_div,div_self hd,one_div,inv_I,neg_im,I_im]
  have he (x : ℂ) (hx : x ∈ V) :
      f z ≤ f x ∧ (f x = f z → x = z) := by
    obtain ⟨r,hr⟩ := (height_eq hd).mp (hV x hx)
    have hle : r ≤ 0 := le_of_not_gt fun hpos =>
      hno ⟨h,r,hpos,hr ▸ subset_convexHull ℝ V hx⟩
    rw [hr,map_add,map_smul,hf,smul_eq_mul]
    exact ⟨by linarith,fun h => by rw [show r = 0 by linarith,zero_smul,add_zero]⟩
  have hz := cut_hull (f := f) (b := f z) (fun x hx => (he x hx).1) h rfl
  by_contra hn
  have hem : {x ∈ V | f x = f z} = ∅ := by
    apply eq_empty_of_forall_notMem
    rintro x ⟨hx,hf⟩
    exact hn ((he x hx).2 hf ▸ hx)
  rw [hem,convexHull_empty] at hz
  exact hz

private theorem bottom_source (hd : d ≠ 0) (h : bottom (convexHull ℝ V) z d ≠ 0) :
    z ∈ V := by
  have hf := bottom_face hd h
  let W := {x ∈ V | height d x = height d z}
  have hz : z ∈ convexHull ℝ W :=
    cut_hull (fun x hx => hf.low x (subset_convexHull ℝ V hx)) hf.mem rfl
  have hs : convexHull ℝ W ⊆ convexHull ℝ V := convexHull_mono fun _ h => h.1
  have hn (e : ℂ) (he : ¬ Ray (convexHull ℝ V) z e) : ¬ Ray (convexHull ℝ W) z e :=
    fun h => he ⟨hs h.1,h.2.imp (fun _ hr => ⟨hr.1,hs hr.2⟩)⟩
  by_cases hr : Ray (convexHull ℝ V) z d
  · have hr' : ¬ Ray (convexHull ℝ V) z (-d) := by
      intro hr'
      have hl : Low (convexHull ℝ V) z d := hf.low
      exact h (by simp [bottom,hr,hr',hl])
    exact (cut_endpoint (neg_ne_zero.mpr hd) hz
      (fun _ hx => by rw [height_neg,height_neg,hx.2]) (hn _ hr')).1
  · exact (cut_endpoint hd hz (fun _ hx => hx.2) (hn _ hr)).1

theorem tip_vertex (hb : Body (convexHull ℝ V)) (hd : d ≠ 0)
    (h : tip (convexHull ℝ V) z d ≠ 0) : z ∈ V := by
  rw [tip_body hb _ hd] at h
  by_cases h' : bottom (convexHull ℝ V) z d = 0
  · rw [h',zero_add] at h
    exact bottom_source (neg_ne_zero.mpr hd) h
  exact bottom_source hd h'

namespace Chain
variable {ι : Type*} [Fintype ι] {s : ℕ} (X : Chain ι)

/-- Each summand is a convex polygon with vertices in the prescribed
additive group. Integer coefficients of either sign are allowed. -/
def VerticesIn (P : AddSubgroup ℂ) : Prop :=
  ∀ i, ∃ V : Set ℂ, V.Finite ∧ V ⊆ P ∧ X.part i = convexHull ℝ V ∧
    (interior (X.part i)).Nonempty

theorem onShifts_of_vertices (L : Shifts s) (h : X.VerticesIn L.P) : X.onShifts L := by
  intro d hd z hz
  by_contra hne
  apply hz
  apply Finset.sum_eq_zero
  intro i _
  obtain ⟨V,hV,hp,he,hi⟩ := h i
  have hb : Body (convexHull ℝ V) :=
    ⟨convex_convexHull ..,hV.isClosed_convexHull _,he ▸ hi⟩
  have hz' : tip (convexHull ℝ V) z d = 0 :=
    by_contra fun ht => hne (hp (tip_vertex hb hd ht))
  rw [he,hz',smul_zero]

end Chain
end Poly.Area
