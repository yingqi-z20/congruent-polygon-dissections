module

public import Poly.TriAxisMotion

@[expose] public section

/-! Normalize the prototype by taking one copy that meets the apex.
Translating this copy down to height zero fixes the vertical orientation
without changing the family of placements. -/
noncomputable section
namespace Poly.TriAxis
open Hepta Set Complex Function

structure Board (k : ℕ) where
  P : Set ℂ
  p : Fin k → Pose
  shape : Region P
  thick : (interior P).Nonempty
  tile : Tiling T (fun i => (p i).iso '' P)

structure Raised (k : ℕ) extends Board k where
  H : ℝ
  low : ℂ
  high : ℂ
  low_mem : low ∈ P
  high_mem : high ∈ P
  low_im : low.im = 0
  high_im : high.im = H
  height_pos : 0 < H
  heights : ∀ z ∈ P, 0 ≤ z.im ∧ z.im ≤ H
  unique_high : ∀ z ∈ P, z.im = H → z = high

variable {k : ℕ}

namespace Board
variable (w : Board k)

def direct : Prop := ∀ i, (w.p i).x = (w.p i).y

def part (i : Fin k) := (w.p i).iso '' w.P

theorem sub (i : Fin k) : w.part i ⊆ T := w.tile.sub i

theorem region (i : Fin k) : Region (w.part i) := w.shape.image _

theorem inside (i : Fin k) : (interior (w.part i)).Nonempty := by
  rw [part,← iso_int]
  exact w.thick.image _

theorem apex_hit : ∃ i, I ∈ w.part i := mem_iUnion.mp (w.tile.cover.symm ▸ top_mem)

theorem injective : Injective w.p := by
  intro i j hij
  by_contra hn
  obtain ⟨z,hz⟩ := w.inside i
  apply disjoint_left.mp (w.tile.apart hn) hz
  rw [← hij]
  exact hz

theorem normalize : ∃ r : Raised k, w.direct → r.direct := by
  obtain ⟨i,hi⟩ := w.apex_hit
  have hc : IsCompact T := ((finite_singleton I).insert 1 |>.insert (-1)).isCompact_convexHull ℝ
  obtain ⟨a,ha,hl⟩ :=
    (hc.of_isClosed_subset (w.region i).closed (w.sub i)).exists_isMinOn
      ⟨I,hi⟩ continuous_im.continuousOn
  have hmin (z : ℂ) (hz : z ∈ w.part i) : a.im ≤ z.im := hl hz
  have ha' : a.im < 1 := by
    by_contra! hn
    have hs : w.part i ⊆ {I} := fun z hz =>
      at_top (w.sub i hz) (le_antisymm (top_bound (w.sub i hz)) (hn.trans (hmin z hz)))
    have h := (w.inside i).mono (interior_mono hs)
    rw [interior_singleton] at h
    exact not_nonempty_empty h
  let t : ℂ := ⟨0,-a.im⟩
  have ht : t.im = -a.im := rfl
  let g := (Pose.shiftBy t).comp (w.p i)
  let f := fun j => (w.p j).comp g.inv
  let Q := g.iso '' w.P
  have hq : Q = shift t (w.part i) := by
    rw [shift,part,image_image]
    apply image_congr
    intro z _
    simp [g]
  have he (j : Fin k) : (f j).iso '' Q = w.part j := by
    simp only [f,Q,part,image_image,Pose.comp_apply,Pose.inv_apply]
  have ht' : Tiling T (fun j => (f j).iso '' Q) := by
    simp_rw [he]
    exact w.tile
  have hw : (interior Q).Nonempty := by
    rw [← iso_int]
    exact w.thick.image _
  refine ⟨⟨⟨Q,f,w.shape.image _,hw,ht'⟩,1-a.im,t+a,t+I,?_,?_,?_,?_,?_,?_,?_⟩,?_⟩
  · change t+a ∈ Q
    rw [hq]
    exact ⟨a,ha,rfl⟩
  · change t+I ∈ Q
    rw [hq]
    exact ⟨I,hi,rfl⟩
  · simp [ht]
  · simp [ht,sub_eq_add_neg,add_comm]
  · linarith
  · change ∀ z ∈ Q, 0 ≤ z.im ∧ z.im ≤ 1-a.im
    rw [hq]
    rintro _ ⟨z,hz,rfl⟩
    rw [add_im,ht]
    constructor <;> linarith [hmin z hz,top_bound (w.sub i hz)]
  · change ∀ z ∈ Q, z.im = 1-a.im → z = t+I
    rw [hq]
    rintro _ ⟨z,hz,rfl⟩ htop
    rw [add_im,ht] at htop
    rw [at_top (w.sub i hz) (by linarith)]
  · intro hd j
    change (f j).x = (f j).y
    simp [f,g,Pose.comp,Pose.inv,Pose.shiftBy,hd j,hd i]

end Board

namespace Raised
variable (w : Raised k)

def d := 1 - w.H
def start (i : Fin k) := (w.p i).t.im - if (w.p i).y then w.H else 0

theorem placed (i : Fin k) {z : ℂ} (hz : z ∈ w.P) : (w.p i).iso z ∈ T :=
  w.sub i ⟨_,hz,rfl⟩

theorem forward {i : Fin k} (h : (w.p i).y = false) (z : ℂ) :
    ((w.p i).iso z).im = w.start i + z.im := by simp [start,h]

theorem backward {i : Fin k} (h : (w.p i).y = true) (z : ℂ) :
    ((w.p i).iso z).im = w.start i + w.H - z.im := by simp [start,h,sub_eq_add_neg]

theorem start_range (i : Fin k) : 0 ≤ w.start i ∧ w.start i ≤ w.d := by
  have h₁ := w.placed i w.low_mem
  have h₂ := w.placed i w.high_mem
  have hl := (mem_triangle _).mp h₁
  have hu := (mem_triangle _).mp h₂
  have h₁' := top_bound h₁
  have h₂' := top_bound h₂
  unfold d
  cases h : (w.p i).y
  · rw [w.forward h,w.low_im] at hl
    rw [w.forward h,w.high_im] at h₂'
    constructor <;> linarith
  · rw [w.backward h,w.high_im] at hu
    rw [w.backward h,w.low_im] at h₁'
    constructor <;> linarith

theorem start_top {i : Fin k} (hi : I ∈ w.part i) : w.start i = w.d := by
  obtain ⟨z,hz,he⟩ := hi
  have h := congrArg Complex.im he
  rw [I_im] at h
  have h' := (w.start_range i).2
  have hu := w.heights z hz
  unfold d at *
  cases hv : (w.p i).y
  · rw [w.forward hv] at h
    linarith
  · rw [w.backward hv] at h
    linarith

end Raised
end Poly.TriAxis
