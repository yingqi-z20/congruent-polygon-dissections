module

public import Poly.TriSevenCoords

@[expose] public section

/-! An oriented probe in place of a generic orbit point. Every point
of a polygonal region admits at least one such probe. This lets us
work at a boundary maximizer without a limiting argument. -/
noncomputable section
namespace Poly.TriSeven
open Set Hepta Complex Filter Topology

variable {P Q : Set ℂ} {z d u : ℂ}

def rot (u : ℂ) (P : Set ℂ) := (fun z => u*z) '' P

def circle (hu : ‖u‖ = 1) : Circle :=
  ⟨u,show u ∈ Metric.sphere (0:ℂ) 1 by rw [Metric.mem_sphere,dist_zero_right,hu]⟩

theorem not_zero (hu : ‖u‖ = 1) : u ≠ 0 := norm_ne_zero_iff.mp (hu.trans_ne one_ne_zero)

theorem rot_region (hu : ‖u‖ = 1) (hp : Region P) : Region (rot u P) :=
  hp.turned (circle hu)

theorem shift_region (d : ℂ) (hp : Region P) : Region (shift d P) :=
  hp.image (IsometryEquiv.addLeft d)

theorem shifted (d : ℂ) (hz : z ∈ P) : z+d ∈ shift d P :=
  ⟨z,hz,add_comm d z⟩

theorem shift_mem {x : ℂ} (hz : z ∈ shift x P) : z-x ∈ P := by
  obtain ⟨w,hw,rfl⟩ := hz
  simpa using hw

theorem rotated (u : ℂ) (hz : z ∈ P) : u*z ∈ rot u P := ⟨z,hz,rfl⟩

theorem rot_mem (hu : u ≠ 0) : u*z ∈ rot u P ↔ z ∈ P := by
  exact ⟨fun ⟨w,hw,h⟩ => mul_left_cancel₀ hu h ▸ hw,rotated u⟩

theorem rot_norm (hu : ‖u‖ = 1) (z : ℂ) : normSq (u*z) = normSq z := by
  rw [normSq_eq_norm_sq,norm_mul,hu,one_mul,normSq_eq_norm_sq]

theorem rot_T (h : Third u) : rot u T = T := by
  change turn (circle h.unit) (frame 3 1) = frame 3 1
  rw [turn_frame]
  change frame 3 u = _
  simp [Hepta.frame,crown,h.cube]

theorem compact (hp : Region P) : IsCompact P := by
  obtain ⟨K,hf,hc,rfl⟩ := hp
  apply hf.isCompact_sUnion
  intro C hC
  obtain ⟨V,hV,rfl⟩ := (hc C hC).finite
  exact hV.isCompact_convexHull ℝ

def mark (P : Set ℂ) (z d : ℂ) : ℤ := bit (Touch P z d (d*I))

theorem mark_nonneg (P : Set ℂ) (z d : ℂ) : 0 ≤ mark P z d :=
  by unfold mark bit; split <;> omega

theorem mark_le (P : Set ℂ) (z d : ℂ) : mark P z d ≤ 1 :=
  by unfold mark bit; split <;> omega

theorem mark_one : mark P z d = 1 ↔ Touch P z d (d*I) := by
  by_cases h : Touch P z d (d*I) <;> simp [mark,h]

theorem mark_mem (hp : Region P) (h : mark P z d = 1) : z ∈ P :=
  ((mark_one.mp h).ray hp.closed).1

theorem mark_absent (hp : Region P) (hz : z ∉ P) (d : ℂ) : mark P z d = 0 :=
  bit_false fun h => hz (h.ray hp.closed).1

theorem mark_mono (hs : P ⊆ Q) (h : mark P z d = 1) : mark Q z d = 1 :=
  mark_one.mpr ((mark_one.mp h).mono fun _ hx => hs hx)

theorem mark_along (h : ∀ᶠ a : ℝ in 𝓝[>] 0, z+a • d ∈ interior P) :
    mark P z d = 1 := by
  apply mark_one.mpr
  apply Eventually.frequently
  apply eventually_bind.mpr
  filter_upwards [h] with a ha
  apply eventually_map.mpr
  exact ((tend_line _ _).eventually (isOpen_interior.eventually_mem ha)).mono
    fun _ hx => interior_subset hx

theorem mark_of_mem (hp : Region P) (hz : z ∈ P) : ∃ d ≠ 0, mark P z d = 1 := by
  obtain ⟨K,_,hc,rfl⟩ := hp
  obtain ⟨C,hC,hz⟩ := mem_sUnion.mp hz
  have hb := (hc C hC).body
  obtain ⟨w,hw,hne⟩ : ∃ w ∈ interior C, w ≠ z := by
    by_contra! h
    have hs : interior C ⊆ {z} := fun x hx => h x hx
    have he := hb.thick.mono (interior_maximal hs isOpen_interior)
    rw [interior_singleton] at he
    exact not_nonempty_empty he
  let d := w-z
  have hd : d ≠ 0 := sub_ne_zero.mpr hne
  have hr : Ray C z d :=
    ⟨hz,1,zero_lt_one,by rw [one_smul,show z+d = w by unfold d; abel]; exact interior_subset hw⟩
  have ht := (tend_line w (d*I)).eventually (isOpen_interior.eventually_mem hw)
  obtain ⟨a,ha,ha'⟩ := (eventually_mem_nhdsWithin.and ht).exists
  have hs : Side C z d (d*I) := by
    apply (left_side hd).mpr
    refine ⟨_,interior_subset ha',?_⟩
    rw [map_add,map_smul,smul_eq_mul,show height d (d*I) = 1 from by
      change (d*I/d).im = 1
      rw [mul_comm d,mul_div_cancel_right₀ _ hd,I_im]]
    have he : height d w = height d z := by
      rw [← sub_eq_zero,← map_sub]
      exact height_self d
    rw [he,mul_one]
    exact lt_add_of_pos_right _ ha
  exact ⟨d,hd,mark_mono (subset_sUnion_of_mem hC)
    (mark_one.mpr ((touch_iff hb (left_ne hd)).mpr ⟨hr,hs⟩))⟩

theorem mark_rot (hu : ‖u‖ = 1) (P : Set ℂ) (z d : ℂ) :
    mark (rot u P) (u*z) (u*d) = mark P z d := by
  change bit (Touch (turn (circle hu) P) _ _ _) = _
  rw [touch_turn]
  change bit (Touch P (u*z/u) (u*d/u) (u*d*I/u)) = _
  rw [mul_assoc u d,mul_div_cancel_left₀ _ (not_zero hu),
    mul_div_cancel_left₀ _ (not_zero hu),mul_div_cancel_left₀ _ (not_zero hu)]
  rfl

theorem mark_shift (P : Set ℂ) (s z d : ℂ) :
    mark (shift s P) z d = mark P (z-s) d := by rw [mark,touch_shift,mark]

theorem mark_T (h : Third u) (z d : ℂ) : mark T (u*z) (u*d) = mark T z d := by
  simpa only [rot_T h] using mark_rot h.unit T z d

theorem mark_sum {ι : Type*} [Fintype ι] {A : ι → Set ℂ} (ht : Tiling Q A)
    (hp : ∀ i, Region (A i)) (z : ℂ) (hd : d ≠ 0) :
    ∑ i, mark (A i) z d = mark Q z d :=
  sum_bit A hp ht.apart ht.cover z (left_ne hd)

end Poly.TriSeven
