module

public import Poly.TriSevenMark

@[expose] public section

/-! In a seven-piece tiling with three central copies, the union of
the other four pieces has threefold symmetry, including on its seams. -/
noncomputable section
namespace Poly.TriSeven
open Set Hepta Complex

variable {P V : Set ℂ} {A : Fin 4 → Set ℂ} {u z d : ℂ}

def seven (P : Set ℂ) (A : Fin 4 → Set ℂ) : Fin 7 → Set ℂ :=
  ![P,rot ω P,rot (ω^2) P,A 0,A 1,A 2,A 3]

private def last (i : Fin 4) : Fin 7 := ⟨i.val+3,by omega⟩

private theorem seven_last (P : Set ℂ) (A : Fin 4 → Set ℂ) (i : Fin 4) :
    seven P A (last i) = A i := by fin_cases i <;> rfl

theorem extras_tile (ht : Tiling T (seven P A)) : Tiling (⋃ i, A i) A := by
  refine ⟨rfl,fun i j hne => ?_⟩
  have hn : last i ≠ last j := fun he => hne (Fin.ext (Nat.add_right_cancel (congrArg Fin.val he)))
  simpa only [seven_last] using ht.apart hn

structure Center (P V : Set ℂ) : Prop where
  shape : Region P
  corner : 1 ∈ P
  sub : P ⊆ T
  ring : Region V
  inside : V ⊆ T
  balance : ∀ z d, d ≠ 0 →
    mark P z d + mark (rot ω P) z d + mark (rot (ω^2) P) z d + mark V z d = mark T z d

theorem center (hp : Region P) (h₁ : 1 ∈ P) (ha : ∀ i, Region (A i))
    (ht : Tiling T (seven P A)) : Center P (⋃ i, A i) := by
  have hreg (i : Fin 7) : Region (seven P A i) := by
    fin_cases i
    · exact hp
    · exact rot_region omega_third.unit hp
    · exact rot_region omega_third.square.unit hp
    · exact ha 0
    · exact ha 1
    · exact ha 2
    · exact ha 3
  refine ⟨hp,h₁,ht.sub 0,region_iUnion ha,iUnion_subset fun i => ?_,?_⟩
  · rw [← seven_last P A i]
    exact ht.sub _
  intro z d hd
  rw [← mark_sum (extras_tile ht) ha z hd,← mark_sum ht hreg z hd]
  simp [Fin.sum_univ_succ,seven,add_assoc]

namespace Center
variable (h : Center P V)
include h

theorem add (hu : Third u) (z : ℂ) (hd : d ≠ 0) :
    mark P z d + mark P (u*z) (u*d) + mark P (u^2*z) (u^2*d) + mark V z d = mark T z d := by
  have h₁ := mark_rot omega_third.unit P (ω^2*z) (ω^2*d)
  have h₂ := mark_rot omega_third.square.unit P (ω*z) (ω*d)
  rw [← mul_assoc,← mul_assoc,← pow_succ',omega_third.cube,one_mul,one_mul] at h₁
  rw [← mul_assoc,← mul_assoc,← pow_succ,omega_third.cube,one_mul,one_mul] at h₂
  have he := h.balance z d hd
  rw [h₁,h₂] at he
  rcases hu.cases with rfl|hh
  · omega
  · rw [hh,← pow_mul,omega_third.fourth]
    exact he

theorem invariant (hu : Third u) (z : ℂ) (hd : d ≠ 0) : mark V (u*z) (u*d) = mark V z d := by
  have hh := h.add hu (u*z) (mul_ne_zero hu.ne hd)
  rw [← mul_assoc u u,← mul_assoc u u,← pow_two,← mul_assoc (u^2) u,← mul_assoc (u^2) u,
    ← pow_succ,hu.cube,one_mul,one_mul,mark_T hu] at hh
  have he := h.add hu z hd
  omega

theorem rotate (hu : Third u) (hz : z ∈ V) : u*z ∈ V := by
  obtain ⟨d,hd,hm⟩ := mark_of_mem h.ring hz
  exact mark_mem h.ring ((h.invariant hu z hd).trans hm)

theorem exclude (hu : Third u) (hd : d ≠ 0) (hv : mark V z d = 1) :
    mark P (u^2*z) (u^2*d) = 0 := by
  have hh := h.add hu z hd
  have h₁ := mark_nonneg P z d
  have h₂ := mark_nonneg P (u*z) (u*d)
  have h₃ := mark_nonneg P (u^2*z) (u^2*d)
  have h₄ := mark_le T z d
  omega

theorem cover (hu : Third u) (hz : z ∈ T) : z ∈ P ∨ u*z ∈ P ∨ u^2*z ∈ P ∨ z ∈ V := by
  have hT : Region T := region_cell ⟨⟨_,crown_finite (by decide : 0 < 3),rfl⟩,
    TriGrid.frame_interior (by decide)⟩
  obtain ⟨d,hd,hm⟩ := mark_of_mem hT hz
  by_contra! hn
  have hh := h.add hu z hd
  rw [mark_absent h.shape hn.1,mark_absent h.shape hn.2.1,
    mark_absent h.shape hn.2.2.1,mark_absent h.ring hn.2.2.2,hm] at hh
  omega

end Center
end Poly.TriSeven
