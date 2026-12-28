module
public import Hepta.ArcAll
public import Hepta.FinePlan

@[expose] public section
noncomputable section
namespace Hepta.Fine
open Complex
open scoped ComplexConjugate

open Q42

open Petal Arc

open Set

def reverseLayout (L : Layout 7) : Layout 7 := by
  let A := mirror true
  let N := L.rebase A
  let g := fun i => (N.f i).trans A
  have ha (i) : g i '' N.P = A '' N.part i := (image_image A (N.f i) N.P).symm
  refine ⟨N.P,g,N.shape,N.thick,?_,?_⟩
  · simp_rw [ha]
    rw [← image_iUnion,show (⋃ i, N.part i) = _ from N.cover]
    exact flip_frame 7
  intro i j h
  rw [ha,ha,← iso_int,← iso_int]
  exact disjoint_image_of_injective A.injective (N.apart h)

theorem reverse_apply (L : Layout 7) (i : Fin 5) (z : ℂ) :
    (reverseLayout L).f i z = conj (L.f i (conj z)) := by
  have he : (mirror true).symm z = conj z := by
    rw [IsometryEquiv.symm_apply_eq,mirror_apply,swapConj_true,conj_conj]
  change mirror true (L.f i ((mirror true).symm z)) = _
  rw [he,mirror_apply,swapConj_true]

variable {L : Layout 7} {n : ℕ}

def dual (F : Fan L n) : Fan (reverseLayout L) n where
  pos := F.pos
  η := conj F.η
  unit := by rw [norm_conj,F.unit]
  cyc := by rw [← map_pow,F.cyc,map_one]
  c := F.c
  g := ((mirror true).trans F.g).trans (mirror true)
  rev := F.rev
  perm := F.perm
  single z := by rw [reverse_apply,F.single,conj_conj]
  paired z := by rw [reverse_apply,F.paired,conj_conj]
  before z := by
    simp only [reverse_apply,F.before,map_add,map_mul,map_pow,map_sub,conj_ofReal,
      IsometryEquiv.trans_apply,mirror_apply,swapConj_true]
  after z := by
    simp only [reverse_apply,F.after,map_add,map_mul,map_sub,conj_ofReal,
      IsometryEquiv.trans_apply,mirror_apply,swapConj_true]
  middle z := by
    rw [reverse_apply,F.middle]
    cases F.rev <;> rfl

theorem dual_g (F : Fan L n) (z : ℂ) : (dual F).g z=conj (F.g (conj z)) := rfl

end Hepta.Fine
