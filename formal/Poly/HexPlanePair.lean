module

public import Poly.HexPlanePairLines
public import Poly.HexPlaneStripMotion

@[expose] public section

/-!
# A prime number of copies made from two parallelograms

The two parallelograms need not be congruent, incident, or even in
contact. Their positions and generating vectors are all free parameters.
-/

noncomputable section
namespace Poly
open Hepta Set HexStrip HexArrows HexPair

/-- A prototype decomposed into two arbitrary nondegenerate parallelograms. -/
structure Duo (P : Set ℂ) where
  c : Fin 2 → ℂ
  u : Fin 2 → ℂ
  v : Fin 2 → ℂ
  hu : ∀ l, u l ≠ 0
  hv : ∀ l, height (u l) (v l) ≠ 0
  tiling : Tiling P (fun l => para (c l) (u l) (v l))

def TwoDissection (p : ℕ) : Prop :=
  ∃ D : Dissection 6 p, Nonempty (Duo D.P)

namespace Duo

variable {p : ℕ} {P : Set ℂ}

def reorder (S : Duo P) (F : Fin 2 → Prop) [DecidablePred F] : Duo P where
  c := S.c
  u l := if F l then S.u l else S.v l
  v l := if F l then S.v l else S.u l
  hu l := by
    split
    · exact S.hu _
    · exact fun e => S.hv _ (by rw [e,map_zero])
  hv l := by
    split
    · exact S.hv _
    · exact reverse_height_ne (S.hv _)
  tiling := by
    have h (l) : para (S.c l) (if F l then S.u l else S.v l)
        (if F l then S.v l else S.u l) = para (S.c l) (S.u l) (S.v l) := by
      split
      · rfl
      · exact para_swap ..
    simp_rw [h]
    exact S.tiling

variable (D : Dissection 6 p) (S : Duo D.P)

def paving : Paving (2*3) (Faces p 2) where
  p t := D.f t.1 (S.c t.2)
  u t := (D.f t.1).toRealLinearIsometryEquiv (S.u t.2)
  v t := (D.f t.1).toRealLinearIsometryEquiv (S.v t.2)
  hu t := mt (D.f t.1).toRealLinearIsometryEquiv.map_eq_zero_iff.mp (S.hu t.2)
  hv t := iso_height_ne _ (S.hu t.2) (S.hv t.2)
  tiling := by
    have h := D.tiling.bind (B := fun i j => D.f i '' para (S.c j) (S.u j) (S.v j))
      (fun i => S.tiling.image _)
    simp only [iso_para] at h
    exact h

theorem copies : Copies (S.paving D) := by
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

def model : Model p where
  T := S.paving D
  A := (S.paving D).axes (n := 3) le_rfl
  C := S.copies D
  x l := ‖S.u l‖ / sideLength 3
  y l := ‖S.v l‖ / sideLength 3
  hx t := by
    rw [Paving.Axes.abs_a _ le_rfl]
    exact congrArg (fun r => r / sideLength 3) ((D.f t.1).toRealLinearIsometryEquiv.norm_map _)
  hy t := by
    rw [Paving.Axes.abs_b _ le_rfl]
    exact congrArg (fun r => r / sideLength 3) ((D.f t.1).toRealLinearIsometryEquiv.norm_map _)

theorem area_pos (l) : 0 < (S.model D).area l := by
  have hs := sideLength_pos le_rfl
  have vn : S.v l ≠ 0 := fun e => S.hv l (by rw [e,map_zero])
  exact mul_pos (div_pos (norm_pos_iff.mpr (S.hu l)) hs) (div_pos (norm_pos_iff.mpr vn) hs)

include S in
theorem orient (hp : p.Prime) (h : 3 < p) :
    ∃ R : Duo D.P, ∀ l, Good p ((R.model D).y l) := by
  classical
  let F l := Good p ((S.model D).y l)
  refine ⟨S.reorder F,fun l => ?_⟩
  change Good p (‖if F l then S.v l else S.u l‖ / sideLength 3)
  split
  · assumption
  · rename_i e
    exact ((S.model D).good_side hp h l).resolve_right e

end Duo

/-- `hexagon/two.zh.md`. Reflections are allowed, including for
disconnected prototypes. -/
theorem hexagon_two_impossible {p : ℕ} (hp : p.Prime) (h : 3 < p) :
    ¬ TwoDissection p := by
  rintro ⟨D,⟨S⟩⟩
  obtain ⟨R,hr⟩ := S.orient D hp h
  let M := R.model D
  exact M.layout.impossible hp h M.unit (M.tests hp hr) (R.area_pos D 0) (R.area_pos D 1)

end Poly
