module

public import Poly.HexStripTheorem
public import Poly.HexPlaneParallelGraph

@[expose] public section

/-! A finite union of parallel strips, with independent polygonal paths.
Reversing a sweep preserves its region and normalizes all sweep vectors. -/

noncomputable section
namespace Poly
open Hepta Set HexStrip HexArrows

variable {P : Set ℂ} {p r : ℕ}

def HexStrip.Strip.reverse (S : Strip P) : Strip P where
  m := S.m
  pos := S.pos
  w := -S.w
  wn := neg_ne_zero.mpr S.wn
  p i := S.p i + S.w
  nonparallel i := by
    rw [add_sub_add_right_eq_sub,height_neg,ne_eq,neg_eq_zero]
    exact S.nonparallel i
  tiling := by
    have e (i : Fin S.m) :
        para (S.p i.val + S.w) (-S.w) (S.p (i.val+1) + S.w - (S.p i.val + S.w)) =
        para (S.p i.val) S.w (S.p (i.val+1) - S.p i.val) := by
      rw [add_sub_add_right_eq_sub,para_swap,← para_reverse,para_swap]
    simp_rw [e]
    exact S.tiling

theorem HexStrip.Strip.align (S : Strip P) {w : ℂ} (hw : w ≠ 0)
    (hs : height w S.w = 0) (he : ‖S.w‖ = ‖w‖) :
    ∃ R : Strip P, R.w = w ∧ R.totalLength = S.totalLength := by
  obtain ⟨a,ha⟩ := (height_eq hw).mp (show height w S.w = height w 0 by rw [hs,map_zero])
  rw [zero_add] at ha
  rw [ha,norm_smul,Real.norm_eq_abs] at he
  have h : |a| = 1 := mul_right_cancel₀ (norm_ne_zero_iff.mpr hw) (by rwa [one_mul])
  rcases (abs_eq zero_le_one).mp h with h|h
  · exact ⟨S,by rwa [h,one_smul] at ha,rfl⟩
  · refine ⟨S.reverse,by change -S.w = w; rw [ha,h,neg_one_smul,neg_neg],?_⟩
    simp only [Strip.totalLength,Strip.reverse,add_sub_add_right_eq_sub]
    rfl

/-- Each path has its own positive number of legs. Neither incidence
nor connectedness between the strips is required. -/
structure ParallelStrips (P : Set ℂ) (r : ℕ) where
  Q : Fin r → Set ℂ
  S : ∀ j, Strip (Q j)
  w : ℂ
  wn : w ≠ 0
  same : ∀ j, (S j).w = w
  tiling : Tiling P Q

def ParallelDissection (n p r : ℕ) : Prop :=
  ∃ D : Dissection n p, Nonempty (ParallelStrips D.P r)

namespace ParallelStrips

theorem of_parallel (Q : Fin r → Set ℂ) (S : ∀ j, Strip (Q j)) (ht : Tiling P Q)
    {w : ℂ} (hw : w ≠ 0) (hs : ∀ j, height w (S j).w = 0)
    (he : ∀ j, ‖(S j).w‖ = ‖w‖) :
    ∃ R : ParallelStrips P r, R.w = w ∧ ∀ j, (R.S j).totalLength = (S j).totalLength := by
  choose T h h' using fun j => (S j).align hw (hs j) (he j)
  exact ⟨⟨Q,T,w,hw,h,ht⟩,rfl,h'⟩

variable (R : ParallelStrips P r)

abbrev Leg := Σ j, Fin (R.S j).m

def c (t : R.Leg) := (R.S t.1).p t.2.val

def v (t : R.Leg) := (R.S t.1).p (t.2.val + 1) - R.c t

theorem nonparallel (t : R.Leg) : height R.w (R.v t) ≠ 0 := by
  rw [← R.same t.1]
  exact (R.S t.1).nonparallel t.2

theorem tiles : Tiling P (fun l => para (R.c l) R.w (R.v l)) := by
  have h (j) : Tiling (R.Q j) (fun i : Fin (R.S j).m =>
      para (R.c ⟨j,i⟩) R.w (R.v ⟨j,i⟩)) := by
    rw [← R.same j]
    exact (R.S j).tiling
  constructor
  · rw [iUnion_sigma]
    exact (iUnion_congr (fun j => (h j).cover)).trans R.tiling.cover
  · rintro ⟨j,i⟩ ⟨k,l⟩ hne
    by_cases hj : j = k
    · subst k
      exact (h j).apart (show i ≠ l from fun he => hne (by rw [he]))
    · exact (R.tiling.apart hj).mono (interior_mono ((h j).sub i)) (interior_mono ((h k).sub l))

abbrev size := Fintype.card R.Leg
def order : Fin R.size ≃ R.Leg := (Fintype.equivFin R.Leg).symm

variable (D : Dissection 6 p) (H : ParallelStrips D.P r)

def paving : Paving (2*3) (Faces p H.size) where
  p t := D.f t.1 (H.c (H.order t.2))
  u t := (D.f t.1).toRealLinearIsometryEquiv H.w
  v t := (D.f t.1).toRealLinearIsometryEquiv (H.v (H.order t.2))
  hu t := mt (D.f t.1).toRealLinearIsometryEquiv.map_eq_zero_iff.mp H.wn
  hv t := iso_height_ne _ H.wn (H.nonparallel (H.order t.2))
  tiling := by
    have h := D.tiling.bind (B := fun i j => D.f i '' para (H.c (H.order j)) H.w
      (H.v (H.order j))) (fun i => (H.tiles.reindex H.order).image _)
    simp only [iso_para] at h
    exact h

theorem copies : Copies (H.paving D) := by
  constructor
  intro a b
  let g := (D.f a).toRealLinearIsometryEquiv.symm.trans (D.f b).toRealLinearIsometryEquiv
  refine ⟨g,?_,?_,?_⟩
  · intro l
    simp [g,paving]
  · intro l
    simp [g,paving]
  · intro l m
    simp only [paving,g,LinearIsometryEquiv.trans_apply,← iso_sub,
      LinearIsometryEquiv.symm_apply_apply]

end ParallelStrips
end Poly
