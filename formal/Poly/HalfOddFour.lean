module

public import Poly.HalfOdd
public import Poly.SectorLiftArea

@[expose] public section

/-! Two of four congruent parts cannot lie in a common closed half
of an odd regular polygon. -/
noncomputable section
namespace Poly.HalfOdd
open Hepta Set Complex MeasureTheory
open scoped ComplexConjugate
variable {n : ℕ} {S T : Set ℂ}

private theorem region_regular (h : Region T) : T ⊆ closure (interior T) := by
  obtain ⟨K,_,hc,rfl⟩ := h
  rintro z ⟨C,hC,hz⟩
  apply closure_mono (interior_mono (subset_sUnion_of_mem hC))
  have hb := (hc C hC).body
  rw [hb.convex.closure_interior_eq_closure_of_nonempty_interior hb.thick]
  exact subset_closure hz

private theorem fill (hs : Region S) (ht : Region T) (h : S ⊆ T)
    (he : volume.real S = volume.real T) : S = T := by
  have hf : volume S ≠ ⊤ := (region_compact hs).measure_lt_top.ne
  have hf' : volume T ≠ ⊤ := (region_compact ht).measure_lt_top.ne
  have hz : volume (T \ S) = 0 := by
    rw [measure_sdiff h hs.closed.measurableSet.nullMeasurableSet hf,
      (ENNReal.toReal_eq_toReal_iff' hf hf').mp he,tsub_self]
  refine Subset.antisymm h fun z hzt => ?_
  by_contra hzs
  have hn : (Sᶜ ∩ interior T).Nonempty :=
    mem_closure_iff.mp (region_regular ht hzt) _ hs.closed.isOpen_compl hzs
  have hp := (hs.closed.isOpen_compl.inter isOpen_interior).measure_pos volume hn
  have hsub : Sᶜ ∩ interior T ⊆ T \ S := fun _ hx => ⟨interior_subset hx.2,hx.1⟩
  exact hp.ne' (measure_mono_null hsub hz)

private theorem two_area (hs : Region S) (ht : Region T)
    (ha : Disjoint (interior S) (interior T)) :
    volume.real (S ∪ T) = volume.real S + volume.real T := by
  let A (b : Bool) := if b then T else S
  have hu : Tiling (S ∪ T) A := by
    constructor
    · ext z; simp [A]
    · rintro (_|_) (_|_) h
      · exact (h rfl).elim
      · exact ha
      · exact ha.symm
      · exact (h rfl).elim
  have h : ∀ i, Region (A i) := by rintro (_|_); exact hs; exact ht
  rw [hu.area_sum h,Fintype.sum_bool,add_comm]
  rfl

theorem upper_shape (hn : 3 ≤ n) (ho : Odd n) : Region (upper n) := by
  obtain ⟨m,rfl⟩ := ho
  exact upper_region (by omega)

theorem conj_frame {z : ℂ} (hz : z ∈ frame n 1) : conj z ∈ frame n 1 := by
  rw [← flip_frame]
  exact mem_image_of_mem _ hz

private theorem upper_pos {z : ℂ} (hz : z ∈ interior (upper n)) : 0 < z.im := by
  obtain ⟨r,hr,h⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hz)
  have h' : z - (r/2) • I ∈ Metric.ball z r := by
    rw [Metric.mem_ball, dist_eq_norm, sub_right_comm, sub_self, zero_sub,
      norm_neg, norm_smul, norm_I, mul_one,Real.norm_of_nonneg (by positivity : 0 ≤ r/2)]
    linarith
  have hs : 0 ≤ (z-(r/2) • I).im := (h h').2
  simp only [sub_im,smul_im,smul_eq_mul,I_im,mul_one] at hs
  linarith

theorem upper_area (hn : 3 ≤ n) (ho : Odd n) :
    volume.real (frame n 1) = 2 * volume.real (upper n) := by
  have hs := upper_shape hn ho
  let g := conjLIE.toIsometryEquiv
  have hc : upper n ∪ g '' upper n = frame n 1 := by
    apply Subset.antisymm
    · rintro z (hz|⟨x,hx,rfl⟩)
      · exact hz.1
      · exact conj_frame hx.1
    · intro z hz
      rcases le_total 0 z.im with hi|hi
      · exact Or.inl ⟨hz,hi⟩
      · exact Or.inr ⟨conj z,⟨conj_frame hz,by simpa⟩,conj_conj z⟩
  have ha : Disjoint (interior (upper n)) (interior (g '' upper n)) := by
    apply disjoint_left.mpr
    intro z hz h
    obtain ⟨w,hw,rfl⟩ := interior_subset h
    have he : 0 < (conj w).im := upper_pos hz
    exact (not_lt_of_ge hw.2) (neg_pos.mp he)
  rw [← hc,two_area hs (hs.image g) ha,area_image_iso g hs.closed,two_mul]

/-- At most one part of a four-way dissection can be contained in
an isometric copy of the closed upper half. -/
theorem no_two_in_half (D : Dissection n 4) (hn : 3 ≤ n) (ho : Odd n)
    (u : Iso) {i j : Fin 4} (hi : D.part i ⊆ u '' upper n) (hj : D.part j ⊆ u '' upper n) :
    i = j := by
  by_contra hne
  have hf : volume.real (frame n 1) = 4 * volume.real D.P := by
    rw [D.tiling.area_sum D.region]
    simp [Dissection.part,area_image_iso _ D.shape.closed]
  have hu := upper_shape hn ho
  have h : volume.real (D.part i ∪ D.part j) = volume.real (u '' upper n) := by
    rw [two_area (D.region i) (D.region j) (D.apart hne),area_image_iso u hu.closed,
      Dissection.part,Dissection.part,area_image_iso _ D.shape.closed,area_image_iso _ D.shape.closed]
    linarith [upper_area hn ho]
  have e := fill (region_union (D.region i) (D.region j)) (hu.image u) (union_subset hi hj) h
  exact no_two_congruent hn ho D.shape u (D.f i) (D.f j) e (D.apart hne)

end Poly.HalfOdd
