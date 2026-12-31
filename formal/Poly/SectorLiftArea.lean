module

public import Poly.SectorLift
public import Mathlib.Analysis.Convex.Measure
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

@[expose] public section

/-!
Area of a finite polygonal dissection and its restriction to one
sector. The measure arguments for seams and isometries below follow
`Hepta/Centroid.lean`, independently of the seven-gon specializations.
-/

noncomputable section
namespace Poly
open Set Hepta Complex MeasureTheory Function
open scoped ENNReal Classical

variable {ι : Type*} {S : Set ℂ} {F : ι → Set ℂ}

theorem region_compact (h : Region S) : IsCompact S := by
  obtain ⟨K,hK,hc,rfl⟩ := h
  refine hK.isCompact_sUnion fun C hC => ?_
  obtain ⟨V,hV,rfl⟩ := (hc C hC).finite
  exact hV.isCompact_convexHull ℝ

theorem region_boundary_null (h : Region S) : volume (S \ interior S) = 0 := by
  obtain ⟨K,hK,hc,rfl⟩ := h
  let := hK.fintype
  refine measure_mono_null (t := ⋃ c : K, frontier c.val) ?_ ?_
  · rintro z ⟨⟨C,hC,hz⟩,hi⟩
    exact mem_iUnion.mpr ⟨⟨C,hC⟩,subset_closure hz,
      fun hint => hi (interior_mono (subset_sUnion_of_mem hC) hint)⟩
  · exact measure_iUnion_null fun c => (hc _ c.property).body.convex.addHaar_frontier _

theorem area_image_iso (g : Iso) (hc : IsClosed S) : volume.real (g '' S) = volume.real S := by
  have h := (measurePreserving_add_left (volume : Measure ℂ) (g 0)).comp
    g.toRealLinearIsometryEquiv.measurePreserving
  have he : (fun x => g 0 + x) ∘ g.toRealLinearIsometryEquiv = g := by
    funext z
    rw [comp_apply,IsometryEquiv.toRealLinearIsometryEquiv_apply,add_sub_cancel]
  rw [he] at h
  have hm := h.measure_preimage (g.toHomeomorph.isClosedMap S hc).measurableSet.nullMeasurableSet
  change volume (g ⁻¹' (g '' S)) = volume (g '' S) at hm
  rw [preimage_image_eq _ g.injective] at hm
  exact congrArg ENNReal.toReal hm.symm

/-- Ordinary real areas add over any finite tiling by polygonal unions. -/
theorem Tiling.area_sum [Fintype ι] (ht : Tiling S F) (hf : ∀ i, Region (F i)) :
    volume.real S = ∑ i, volume.real (F i) := by
  have hd : Pairwise (AEDisjoint volume on F) := by
    intro i j hij
    refine measure_mono_null ?_ (measure_union_null (region_boundary_null (hf i))
      (region_boundary_null (hf j)))
    rintro z ⟨hz,hw⟩
    by_cases h : z ∈ interior (F i)
    · exact Or.inr ⟨hw,disjoint_left.mp (ht.apart hij) h⟩
    · exact Or.inl ⟨hz,h⟩
  rw [measureReal_def, ← ht.cover,
    measure_iUnion₀ hd (fun i => (hf i).closed.measurableSet.nullMeasurableSet), tsum_fintype]
  exact ENNReal.toReal_sum (fun i _ => (region_compact (hf i)).measure_lt_top.ne)

namespace Lift
variable {d : ℕ} {T : Template} {A : ι → Move}

def labelArea (d : ℕ) (T : Template) (l : Label) : ℝ :=
  volume.real (mark (2*d) l '' T.E l)

private def portion (d : ℕ) (T : Template) (A : ι → Move)
    (s : ℕ) (q : ι × Label) : Set ℂ :=
  if slot d (A q.1) q.2 ≡ s [MOD 2*d] then
    action (2*d) (A q.1) '' (mark (2*d) q.2 '' T.E q.2) else ∅

private theorem portion_region (hd : 2 ≤ d) (T : Template) (A : ι → Move)
    (s : ℕ) (q : ι × Label) : Region (portion d T A s q) := by
  unfold portion
  split
  · exact (mark_region (by omega : 3 ≤ 2*d) T q.2).image _
  · exact ⟨∅,finite_empty,by simp,by simp⟩

private theorem portion_tiling [Finite ι] (hd : 2 ≤ d) (hl : Legal T A) (ht : Tiles d T A)
    {s : ℕ} (i : Fin (2*d)) (hi : s ≡ i.val + 1 [MOD 2*d]) :
    Tiling (sec (2*d) i) (portion d T A s) := by
  have hn : 3 ≤ 2*d := by omega
  constructor
  · apply Subset.antisymm
    · apply iUnion_subset
      intro q
      unfold portion
      split
      · rename_i h
        exact mark_sub_sec hd hl _ _ _ (h.trans hi)
      · exact empty_subset _
    · have hc : IsClosed (⋃ q, portion d T A s q) :=
        isClosed_iUnion_of_finite fun q => (portion_region hd T A s q).closed
      have hs : interior (sec (2*d) i) ⊆ ⋃ q, portion d T A s q := by
        intro z hz
        have h := sec_sub_frame hn i (interior_subset hz)
        rw [← ht.cover] at h
        obtain ⟨j,hj⟩ := mem_iUnion.mp h
        rw [image_piece] at hj
        obtain ⟨l,hl'⟩ := mem_iUnion.mp hj
        obtain ⟨i',hi'⟩ := slot_exists hd (slot d (A j) l)
        have he := sec_forced hn hz (mark_sub_sec hd hl j l i' hi' hl')
        subst i'
        apply mem_iUnion.mpr
        refine ⟨(j,l), ?_⟩
        simpa only [portion, ite_eq_left (hi'.trans hi.symm)] using hl'
      have hcell := sector_cell hn i
      have hs' := closure_minimal hs hc
      rw [hcell.body.convex.closure_interior_eq_closure_of_nonempty_interior hcell.thick,
        hcell.body.closed.closure_eq] at hs'
      exact hs'
  · rintro ⟨j,l⟩ ⟨j',l'⟩ hne
    simp only [portion]
    split_ifs with h h' <;> try simp
    have hj : j ≠ j' := by
      rintro rfl
      exact hne (Prod.ext rfl (slot_injective hd _ (h.trans h'.symm)))
    exact (ht.apart hj).mono
      (interior_mono (image_mono (subset_iUnion (fun b => mark (2*d) b '' T.E b) l)))
      (interior_mono (image_mono (subset_iUnion (fun b => mark (2*d) b '' T.E b) l')))

theorem sec_area_eq {n : ℕ} (hn : 3 ≤ n) (i : Fin n) :
    volume.real (sec n i) = volume.real (sec n ⟨0,by omega⟩) := by
  let m : Move := ⟨i.val,false,0⟩
  have he : action n m '' sec n ⟨0,by omega⟩ = sec n i := by
    rw [sec,sec,iso_hull]
    simp [image_insert_eq, action_apply,m,pow_succ]
  rw [← he]
  exact area_image_iso _ (sector_cell hn _).body.closed

/-- Each sector receives the same positive area. For a given move and
label, its contribution is the entire label area or zero. -/
theorem area_balance [Fintype ι] (hd : 2 ≤ d) (hl : Legal T A) (ht : Tiles d T A) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℕ, C =
      ∑ j, ∑ l : Label, if slot d (A j) l ≡ s [MOD 2*d] then labelArea d T l else 0 := by
  have hn : 3 ≤ 2*d := by omega
  let i₀ : Fin (2*d) := ⟨0,by omega⟩
  refine ⟨volume.real (sec (2*d) i₀), ?_, ?_⟩
  · have hc := sector_cell hn i₀
    exact ENNReal.toReal_pos (volume.measure_pos_of_nonempty_interior hc.thick).ne'
      (region_compact (region_cell hc)).measure_lt_top.ne
  · intro s
    obtain ⟨i,hi⟩ := slot_exists hd s
    rw [show volume.real (sec (2*d) i₀) = volume.real (sec (2*d) i) from (sec_area_eq hn i).symm,
      (portion_tiling hd hl ht i hi).area_sum (portion_region hd T A s), Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
    simp only [portion]
    split
    · exact area_image_iso _ (mark_region hn T l).closed
    · rw [measureReal_def, measure_empty, ENNReal.toReal_zero]

end Lift
end Poly
