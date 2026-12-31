module

public import Poly.HexStripPara
public import Poly.Sector

@[expose] public section

/-! Lifting edge increments for a genuine tiling by parallelograms. -/

noncomputable section
namespace Poly.HexStrip
open Set Hepta Complex Filter Topology

/-- Increment of the coordinate in direction d along an edge w. -/
def delta (d w : ℂ) : ℝ := if height d w = 0 then along d w else 0

@[simp] theorem delta_zero (d : ℂ) : delta d 0 = 0 := by simp [delta]
theorem delta_self {d : ℂ} (hd : d ≠ 0) : delta d d = 1 := by simp [delta,along_self hd]

theorem delta_smul (a : ℝ) (d w : ℂ) : delta d (a • w) = a * delta d w := by
  by_cases ha : a = 0
  · simp [ha]
  simp only [delta,map_smul,smul_eq_mul,mul_eq_zero,ha,false_or,mul_ite,mul_zero]

@[simp] theorem delta_neg (d w : ℂ) : delta d (-w) = -delta d w := by
  simpa only [neg_one_smul,neg_one_mul] using delta_smul (-1) d w

theorem delta_norm {d w : ℂ} (hd : d ≠ 0) (hw : height d w = 0) :
    |delta d w| = ‖w‖ / ‖d‖ := by
  obtain ⟨a,ha⟩ := (height_eq hd).mp (show height d w = height d 0 by rw [hw,map_zero])
  rw [ha,zero_add,delta_smul,delta_self hd,mul_one,norm_smul,Real.norm_eq_abs,
    mul_div_cancel_right₀ _ (norm_ne_zero_iff.mpr hd)]

/-- For an oblique parallelogram, extend the prescribed edge increments
linearly across its interior. The origin of the local primitive is p. -/
def localCoord (d p : ℂ) {u v : ℂ} (hu : u ≠ 0) (hv : height u v ≠ 0)
    (z : ℂ) : ℝ :=
  ((paraMap p hu hv).symm z).1 * delta d u + ((paraMap p hu hv).symm z).2 * delta d v

private theorem localCoord_eval (d p : ℂ) {u v : ℂ} (hu : u ≠ 0) (hv : height u v ≠ 0)
    (a b : ℝ) :
    localCoord d p hu hv (p + a • u + b • v) = a * delta d u + b * delta d v := by
  have e : p + a • u + b • v = paraMap p hu hv (a,b) := (paraMap_apply p hu hv (a,b)).symm
  rw [localCoord,e,Homeomorph.symm_apply_apply]

private theorem strict_average {a b : ℝ} (ha : a ∈ Icc (0:ℝ) 1)
    (hb : b ∈ Icc (0:ℝ) 1) (hne : a ≠ b) :
    (a+b)/2 ∈ Ioo (0:ℝ) 1 := by
  rcases lt_or_gt_of_ne hne with h | h <;>
    constructor <;> linarith [ha.1,ha.2,hb.1,hb.2]

private theorem localCoord_edge (d p : ℂ) {u v : ℂ} (hu : u ≠ 0) (hv : height u v ≠ 0)
    {x y : ℂ} (hx : x ∈ para p u v) (hy : y ∈ para p u v)
    (hm : (1/2:ℝ) • (x+y) ∉ interior (para p u v)) :
    localCoord d p hu hv y - localCoord d p hu hv x = delta d (y-x) := by
  obtain ⟨a,ha,b,hb,rfl⟩ := hx
  obtain ⟨c,hc,e,he,rfl⟩ := hy
  rw [localCoord_eval, localCoord_eval]
  by_cases h : a = c
  · subst c
    rw [add_sub_add_left_eq_sub,add_sub_add_left_eq_sub, ← sub_smul,delta_smul]
    ring
  by_cases h' : b = e
  · subst e
    rw [add_sub_add_right_eq_sub,add_sub_add_right_eq_sub,add_sub_add_left_eq_sub, ← sub_smul,delta_smul]
    ring
  exfalso
  apply hm
  rw [para_interior p hu hv]
  refine ⟨((a+c)/2,(b+e)/2),⟨strict_average ha hc h,strict_average hb he h'⟩,?_⟩
  rw [paraMap_apply]
  simp only [real_smul,ofReal_div,ofReal_add,ofReal_ofNat,ofReal_one]
  ring

/-- A tiling by arbitrary, possibly unequal, nondegenerate parallelograms.
There is no restriction on the axes or the contact pattern. -/
structure Paving (n : ℕ) (ι : Type*) where
  p : ι → ℂ
  u : ι → ℂ
  v : ι → ℂ
  hu : ∀ i, u i ≠ 0
  hv : ∀ i, height (u i) (v i) ≠ 0
  tiling : Tiling (frame n 1) (fun i => para (p i) (u i) (v i))

namespace Paving
variable {n : ℕ} {ι : Type*} (T : Paving n ι)

def tile (i : ι) : Set ℂ := para (T.p i) (T.u i) (T.v i)

theorem cell (i : ι) : Cell (T.tile i) := para_cell _ (T.hu i) (T.hv i)
theorem cover : (⋃ i, T.tile i) = frame n 1 := T.tiling.cover
theorem sub (i : ι) : T.tile i ⊆ frame n 1 := T.cover ▸ subset_iUnion T.tile i

def L (d : ℂ) (i : ι) := localCoord d (T.p i) (T.hu i) (T.hv i)

private theorem apart_cell {i j : ι} (h : i ≠ j) :
    Disjoint (interior (T.tile i)) (T.tile j) := by
  have hs := (T.cell j).body
  have he := hs.convex.closure_interior_eq_closure_of_nonempty_interior hs.thick
  rw [hs.closed.closure_eq] at he
  rw [← he]
  exact (T.tiling.apart h).closure_right isOpen_interior

private theorem compatible (d : ℂ) : Lift.Compatible T.tile (T.L d) := by
  intro i j x hxi y hyi hxj hyj
  by_cases h : i = j
  · rw [h]
  have mid {k : ι} (hx : x ∈ T.tile k) (hy : y ∈ T.tile k) :
      (1/2:ℝ) • (x+y) ∈ T.tile k := by
    rw [smul_add]
    exact (T.cell k).body.convex hx hy (by norm_num) (by norm_num) (by norm_num)
  have hmi := disjoint_right.mp (T.apart_cell h) (mid hxj hyj)
  have hmj := disjoint_right.mp (T.apart_cell (Ne.symm h)) (mid hxi hyi)
  exact (localCoord_edge d _ (T.hu i) (T.hv i) hxi hyi hmi).trans
    (localCoord_edge d _ (T.hu j) (T.hv j) hxj hyj hmj).symm

/-- A normalized global coordinate with the prescribed increments on every
tile, including edges that are subdivided at T-junctions. -/
structure Coord (d : ℂ) where
  F : ℂ → ℝ
  start : F 1 = 0
  agree : ∀ i, ∀ x ∈ T.tile i, ∀ y ∈ T.tile i,
    F y - F x = T.L d i y - T.L d i x

variable [Finite ι]

theorem coord_exists (hn : 3 ≤ n) (d : ℂ) : Nonempty (T.Coord d) := by
  have hn' : 0 < n := by omega
  have bounded : ∀ z ∈ frame n 1, ‖z‖ ≤ 1 := by
    have hsub : crown n 1 ⊆ Metric.closedBall (0:ℂ) 1 := by
      intro z hz
      rw [Metric.mem_closedBall, dist_zero_right]
      exact (crown_unit hn' norm_one hz).le
    intro z hz
    simpa only [Metric.mem_closedBall,dist_zero_right] using
      (convexHull_min hsub (convex_closedBall (0:ℂ) 1) hz)
  obtain ⟨F,hF⟩ := Lift.potential T.tile (T.L d)
    (by rw [T.cover]; exact (crown_finite hn').isCompact_convexHull _)
    (by rw [T.cover]; exact convex_convexHull ..)
    (by rw [T.cover]; exact sec_origin_mem hn)
    (by rw [T.cover]; exact bounded)
    (fun i => (T.cell i).body.closed) (fun i => (T.cell i).body.convex.isPreconnected)
    (T.compatible d)
  exact ⟨fun z => F z - F 1, sub_self _, fun i x hx y hy =>
    by rw [sub_sub_sub_cancel_right, hF i _ hx _ hy]⟩

def coordinate (hn : 3 ≤ n) (d : ℂ) : T.Coord d := (T.coord_exists hn d).some

private theorem low_not_interior {S : Set ℂ} {z w : ℂ} (hw : w ≠ 0) (h : Low S z w) :
    z ∉ interior S := by
  intro hz
  obtain ⟨t,ht,htz⟩ := (eventually_mem_nhdsWithin.and
    ((tend_line z (-(w*I))).eventually (isOpen_interior.eventually_mem hz))).exists
  have hs := h _ (interior_subset htz)
  have he : height w (w*I) = 1 := by
    change (w*I/w).im = 1
    rw [mul_comm,mul_div_cancel_right₀ _ hw,I_im]
  rw [map_add,map_smul,map_neg,he,smul_eq_mul] at hs
  linarith [show 0 < t from ht]

namespace Coord
variable {T} {d : ℂ} (X : T.Coord d)

omit [Finite ι] in
theorem local_value (i : ι) (a b : ℝ) (ha : a ∈ Icc (0:ℝ) 1) (hb : b ∈ Icc (0:ℝ) 1) :
    X.F (T.p i + a • T.u i + b • T.v i) =
      X.F (T.p i) + a * delta d (T.u i) + b * delta d (T.v i) := by
  have h := X.agree i (T.p i) (para_vertices _ _ _).1 _ ⟨a,ha,b,hb,rfl⟩
  have he := localCoord_eval d (T.p i) (T.hu i) (T.hv i) 0 0
  simp only [zero_smul,add_zero,zero_mul] at he
  unfold L at h
  rw [localCoord_eval,he] at h
  linarith

omit [Finite ι] in
theorem fst (i : ι) : X.F (T.p i + T.u i) = X.F (T.p i) + delta d (T.u i) := by
  simpa using X.local_value i 1 0 (by simp) (by simp)

omit [Finite ι] in
theorem snd (i : ι) : X.F (T.p i + T.v i) = X.F (T.p i) + delta d (T.v i) := by
  simpa using X.local_value i 0 1 (by simp) (by simp)

omit [Finite ι] in
theorem both (i : ι) :
    X.F (T.p i + T.u i + T.v i) = X.F (T.p i) + delta d (T.u i) + delta d (T.v i) := by
  simpa using X.local_value i 1 1 (by simp) (by simp)

private theorem segment_inc {p w : ℂ} (x y : ℂ) (hx : x ∈ segment ℝ p (p+w))
    (hy : y ∈ segment ℝ p (p+w)) :
    delta d (y-x) = delta d (y-p) - delta d (x-p) := by
  rw [segment_eq_image',add_sub_cancel_left] at hx hy
  obtain ⟨a,_,rfl⟩ := hx
  obtain ⟨b,_,rfl⟩ := hy
  rw [add_sub_add_left_eq_sub, ← sub_smul,add_sub_cancel_left,add_sub_cancel_left,
    delta_smul,delta_smul,delta_smul,sub_mul]

/-- The lifted increment also holds on whole supporting segments of the
outer polygon. No tile is assumed to contain the entire segment. -/
theorem outer {p w : ℂ} (hp : p ∈ frame n 1) (hq : p+w ∈ frame n 1)
    (hw : w ≠ 0) (hl : Low (frame n 1) p w) :
    X.F (p+w) - X.F p = delta d w := by
  let S := segment ℝ p (p+w)
  have hs : S ⊆ frame n 1 := (convex_convexHull ℝ _).segment_subset hp hq
  have low (z) (hz : z ∈ S) : Low (frame n 1) z w := by
    rw [show S = _ from segment_eq_image' ℝ p (p+w),add_sub_cancel_left] at hz
    obtain ⟨a,_,rfl⟩ := hz
    intro v hv
    rw [height_line]
    exact hl v hv
  have hv : IsPreconnected S := (convex_segment (𝕜 := ℝ) p (p+w)).isPreconnected
  have cons : ∀ x ∈ S, ∀ y ∈ S, X.F y - X.F x = delta d (y-p) - delta d (x-p) := by
    intro x hx y hy
    apply hv.induction₂ (fun a b => X.F b - X.F a = delta d (b-p) - delta d (a-p)) _ _ _ hx hy
    · intro a ha
      have ho := Lift.patch_open T.tile (fun i => (T.cell i).body.closed) a
      have he : a ∈ Lift.patch T.tile a := fun _ h => h
      filter_upwards [eventually_mem_nhdsWithin,
        (ho.eventually_mem he).filter_mono nhdsWithin_le_nhds] with b hb hb'
      have hbu := hs hb
      rw [← T.cover] at hbu
      obtain ⟨i,hbi⟩ := mem_iUnion.mp hbu
      have hai := hb' i hbi
      have hm : (1/2:ℝ) • (a+b) ∈ S := by
        rw [smul_add]
        exact convex_segment (𝕜 := ℝ) p (p+w) ha hb (by norm_num) (by norm_num) (by norm_num)
      have hn : (1/2:ℝ) • (a+b) ∉ interior (T.tile i) := fun h =>
        low_not_interior hw (low _ hm) (interior_mono (T.sub i) h)
      exact (X.agree i a hai b hbi).trans
        ((localCoord_edge d _ (T.hu i) (T.hv i) hai hbi hn).trans (segment_inc a b ha hb))
    · intro a b c _ _ _ h₁ h₂
      linarith
    · intro a b _ _ h
      linarith
  simpa only [add_sub_cancel_left,sub_self,delta_zero,sub_zero] using
    cons p (left_mem_segment ..) (p+w) (right_mem_segment ..)

end Coord
end Paving
end Poly.HexStrip
