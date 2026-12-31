module

public import Poly.HexPlaneCopies
public import Poly.HexStripArrows

@[expose] public section

/-!
# Counting the outermost rows

An arrow is counted if it has a predecessor. A tournament on three
vertices has either one or three such arrows. Each contributes 2q
boundary contacts, while every congruent group contributes equally.
This treats both tournament shapes and arbitrary group sizes at once.
-/

noncomputable section
namespace Poly.HexArrows
open HexStrip Set Classical

def active (R : Axis → Axis → Prop) (i : Axis) := ∃ l, R l i

def total (R : Axis → Axis → Prop) : ℕ :=
  ∑ i, ∑ j, if R i j ∧ active R i then 1 else 0

private theorem active_three (R : Axis → Axis → Prop) (i : Axis) :
    active R i ↔ R 0 i ∨ R 1 i ∨ R 2 i := by
  rw [active,Fin.exists_fin_succ,Fin.exists_fin_two]
  rfl

theorem tournament (R : Axis → Axis → Prop) (irr : ∀ i, ¬ R i i)
    (asym : ∀ i j, R i j → ¬ R j i) (full : ∀ i j, i ≠ j → R i j ∨ R j i) :
    total R = 1 ∨ total R = 3 := by
  have h (i j : Axis) (hij : i ≠ j) : R i j ↔ ¬ R j i :=
    ⟨asym _ _,(full _ _ hij).resolve_right⟩
  have a := h 1 0 (by decide)
  have b := h 2 0 (by decide)
  have c := h 2 1 (by decide)
  simp only [total,Fin.sum_univ_three,active_three,irr,a,b,c]
  by_cases h₁ : R 0 1 <;> by_cases h₂ : R 0 2 <;> by_cases h₃ : R 1 2 <;>
    norm_num [h₁,h₂,h₃]

variable {k r p q : ℕ} {T : Paving (2*3) (Faces k r)} {A : T.Axes}

namespace Copies
variable (C : Copies T) (H : Grid A p q) (h3 : ¬ 3 ∣ k)
include C H h3

theorem every_arrow {i j : Axis} (h : arrow A i j) (a : Fin k) :
    ∃ l : Fin r, A.U (a,l) = i ∧ A.V (a,l) = j := by
  have asy (t s : Faces k r) (h : A.U t = A.V s) : A.V t ≠ A.U s :=
    fun he => H.asymmetric (i := A.U t) (j := A.V t) ⟨t,rfl,rfl⟩ ⟨s,he.symm,h.symm⟩
  obtain ⟨l,h'|h'⟩ := all_pairs (positive T).1 (Nat.mul_pos H.hp H.hq) h3 A.U A.V
    A.distinct asy (fun _ _ => H.uniform) (C.permutes A) a i j (arrow_ne A h)
  · exact ⟨l,h'⟩
  · exact (H.asymmetric h ⟨(a,l),h'⟩).elim

theorem active_iff (t : Faces k r) :
    active (arrow A) (A.U t) ↔ ∃ m : Fin r, A.V (t.1,m) = A.U t := by
  constructor
  · rintro ⟨l,hl⟩
    obtain ⟨m,_,hm⟩ := C.every_arrow H h3 hl t.1
    exact ⟨m,hm⟩
  · rintro ⟨m,hm⟩
    exact ⟨A.U (t.1,m),(t.1,m),rfl,hm⟩

theorem score_sum (i j : Axis) :
    (∑ t, if A.U t = i ∧ A.V t = j then reward A t else 0) =
      (if arrow A i j ∧ active (arrow A) i then 1 else 0) * (2*q) := by
  by_cases h : arrow A i j ∧ active (arrow A) i
  · rw [ite_eq_left h,one_mul,← H.margins h.1]
    apply Finset.sum_congr rfl
    intro t _
    split
    · rename_i ht
      rw [reward,ite_eq_left ((C.active_iff H h3 t).mp (ht.1.symm ▸ h.2))]
    · rfl
  · rw [ite_eq_right h,zero_mul]
    apply Finset.sum_eq_zero
    intro t _
    split
    · rename_i ht
      have na : ¬ active (arrow A) (A.U t) := fun hh => h ⟨⟨t,ht⟩,ht.1 ▸ hh⟩
      rw [reward,ite_eq_right (mt (C.active_iff H h3 t).mpr na)]
    · rfl

theorem side_dvd : k ∣ 2*q := by
  have eq : total (arrow A) * (2*q) = ∑ t, reward A t := by
    rw [total,Finset.sum_mul]
    simp_rw [Finset.sum_mul,← C.score_sum H h3]
    have e (i : Axis) :
        (∑ j, ∑ t, if A.U t = i ∧ A.V t = j then reward A t else 0) =
        ∑ t, if A.U t = i then reward A t else 0 := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro t _
      by_cases h : A.U t = i <;> simp [h]
    simp_rw [e]
    rw [Finset.sum_comm]
    simp
  have hd := C.reward_dvd H
  rw [← eq] at hd
  rcases tournament (arrow A) (fun _ h => arrow_ne A h rfl)
      (fun _ _ => H.asymmetric) (fun _ _ => Grid.complete A) with h|h
  · rwa [h,one_mul] at hd
  · rw [h] at hd
    exact (Nat.prime_three.coprime_iff_not_dvd.mpr h3).symm.dvd_of_dvd_mul_left hd

end Copies

/-- Exchange the two generating sides of every parallelogram. -/
def reversed (T : Paving (2*3) (Faces k r)) : Paving (2*3) (Faces k r) where
  p := T.p
  u := T.v
  v := T.u
  hu t := by intro h; exact T.hv t (by rw [h,map_zero])
  hv t := reverse_height_ne (T.hv t)
  tiling := by
    have he (t : Faces k r) : para (T.p t) (T.v t) (T.u t) = para (T.p t) (T.u t) (T.v t) :=
      para_swap ..
    simp_rw [he]
    exact T.tiling

def reversedAxes (A : T.Axes) : (reversed T).Axes :=
  ⟨A.V,A.U,A.b,A.a,A.hb,A.ha,A.v_eq,A.u_eq⟩

theorem Copies.reverse (C : Copies T) : Copies (reversed T) := by
  constructor
  intro a b
  obtain ⟨g,h₁,h₂,h₃⟩ := C.move a b
  exact ⟨g,h₂,h₁,h₃⟩

/-- Coprime reciprocal lengths force either a multiple of three groups
or at most two groups. No connectedness assumption is used. -/
theorem Copies.dvd_two (C : Copies T) (H : Grid A p q) (h3 : ¬ 3 ∣ k) : k ∣ 2 := by
  have h : Grid (reversedAxes A) q p := ⟨H.hq,H.hp,H.cop.symm,H.hb,H.ha⟩
  have hd := Nat.dvd_gcd (C.reverse.side_dvd h h3) (C.side_dvd H h3)
  rwa [Nat.gcd_mul_left,show Nat.gcd p q = 1 from H.cop,mul_one] at hd

end Poly.HexArrows
