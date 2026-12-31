module

public import Poly.SectorLiftOrbit

@[expose] public section

/-!
The sector model of `even6/sector`. We can verify membership of an
existing dissection by labelling its fragments and checking the real
translations in the designated signed sectors. Each move must act on
the entire prototype.
-/
noncomputable section
namespace Poly.Lift
open Set Hepta Complex
open scoped Classical ComplexConjugate

variable {n d k : ℕ} {ι G : Type*}

def Model (n k : ℕ) : Prop :=
  ∃ d, 2 ≤ d ∧ n = 2*d ∧ ∃ (T : Template) (A : Fin k → Move), Legal T A ∧ Tiles d T A

private def labelMap (hn : 3 ≤ n) (l : Label) : Point ≃ₜ ℂ :=
  (secEquiv hn ⟨0,by omega⟩).toHomeomorph.trans
    ((mirror l.2).trans (sign l.1)).toHomeomorph

private theorem labelMap_eq (hn : 3 ≤ n) (l : Label) : ⇑(labelMap hn l) = mark n l := by
  funext p
  change sign l.1 (mirror l.2 (secEquiv hn ⟨0,by omega⟩ p)) = _
  simp only [secEquiv_apply,pow_zero,one_mul]
  rfl

private theorem inverse_cell (hn : 3 ≤ n) (l : Label) {S : Set ℂ} (hs : Cell S) :
    ∃ V : Finset Point, (interior (convexHull ℝ (V : Set Point))).Nonempty ∧
      (mark n l) ⁻¹' S = convexHull ℝ (V : Set Point) := by
  let g := (mirror l.2).trans (sign l.1)
  let e := secEquiv hn ⟨0,by omega⟩
  obtain ⟨⟨V,hV,rfl⟩,hi⟩ := hs
  let W := e.symm '' (g.symm '' V)
  have hw : W.Finite := (hV.image _).image _
  have inv : mark n l ⁻¹' convexHull ℝ V = (labelMap hn l).symm '' convexHull ℝ V := by
    rw [← labelMap_eq hn]
    exact ((labelMap hn l).image_symm_eq_preimage _).symm
  have he : (mark n l) ⁻¹' convexHull ℝ V = convexHull ℝ (hw.toFinset : Set Point) := by
    rw [hw.coe_toFinset,inv]
    change (fun z => e.symm (g.symm z)) '' convexHull ℝ V = _
    rw [← image_image,iso_hull]
    exact e.symm.toLinearMap.image_convexHull _
  refine ⟨_,?_,he⟩
  rw [← he, inv, ← (labelMap hn l).symm.image_interior]
  exact hi.image _

private theorem inverse_patch [Fintype G] (hn : 3 ≤ n) (l : Label) (C : G → Set ℂ)
    (hc : ∀ g, Cell (C g)) : Patch ((mark n l) ⁻¹' (⋃ g, C g)) := by
  let e := (Fintype.equivFin G).symm
  choose V hv he using fun i => inverse_cell hn l (hc (e i))
  refine ⟨_,V,hv,?_⟩
  simp_rw [← he]
  rw [← preimage_iUnion, e.surjective.iUnion_comp]

private theorem mark_slide (n : ℕ) (l : Label) (m : Move) (p : Point) :
    mark n l p + (m.shift : ℂ) = mark n l (p.1 + offset m l,p.2) := by
  rcases l with ⟨s,t⟩
  cases s <;> simp [mark_apply,offset] <;> ring

theorem model_of_fragments [Fintype ι] [Fintype G] (hd : 2 ≤ d) (hn : n = 2*d)
    (hk : Fintype.card ι = k) (C : G → Set ℂ) (hc : ∀ g, Cell (C g))
    (tag : G → Label) (A : ι → Move) (h₀ : ∃ i, (A i).shift = 0)
    (hl : ∀ i g z, z ∈ C g → z + ((A i).shift : ℂ) ∈ mark n (tag g) '' triangle)
    (ht : Tiling (frame n 1) (fun i => action n (A i) '' (⋃ g, C g))) : Model n k := by
  subst n
  have h : 3 ≤ 2*d := by omega
  let U (l : Label) := ⋃ g : {g // tag g = l}, C g.val
  let E (l : Label) := mark (2*d) l ⁻¹' U l
  have he (l : Label) : Patch (E l) := inverse_patch h l _ (fun g => hc g.val)
  have hshift (i l z) (hz : z ∈ U l) : z + ((A i).shift : ℂ) ∈ mark (2*d) l '' triangle := by
    obtain ⟨⟨g,rfl⟩,hg⟩ := mem_iUnion.mp hz
    exact hl i g z hg
  have hinj (l : Label) : Function.Injective (mark (2*d) l) :=
    labelMap_eq h l ▸ (labelMap h l).injective
  have hi (l : Label) : E l ⊆ triangle := by
    obtain ⟨i,hi⟩ := h₀
    intro p hp
    have h' := hshift i l _ hp
    rw [hi,ofReal_zero, add_zero,(hinj l).mem_set_image] at h'
    exact h'
  let T : Template := ⟨E,he,hi⟩
  have ha : Legal T A := by
    rw [legal_iff]
    intro i l p hp
    have h' := hshift i l (mark (2*d) l p) hp
    rw [mark_slide,(hinj l).mem_set_image] at h'
    exact ⟨h'.1,h'.2.2⟩
  have hp : piece (2*d) T = ⋃ g, C g := by
    have heq (l : Label) : mark (2*d) l '' T.E l = U l := by
      rw [← labelMap_eq h]
      change _ '' (mark (2*d) l ⁻¹' U l) = U l
      rw [← labelMap_eq h, (labelMap h l).surjective.image_preimage]
    simp_rw [piece,heq]
    ext z
    simp only [mem_iUnion,U]
    constructor
    · rintro ⟨_,g,hg⟩
      exact ⟨g.val,hg⟩
    · rintro ⟨g,hg⟩
      exact ⟨tag g,⟨g,rfl⟩,hg⟩
  let e := (Fintype.equivFinOfCardEq hk).symm
  refine ⟨d,hd,rfl,T,fun i => A (e i),fun i => ha (e i),?_⟩
  unfold Tiles
  rw [hp]
  exact ht.reindex e

theorem Model.splits (hm : Model n k) : Splits n k := by
  obtain ⟨d,hd,rfl,T,A,hl,ht⟩ := hm
  simpa using lift_splits hd (by decide : 0 < 1) hl ht (Or.inl odd_one)

end Poly.Lift
