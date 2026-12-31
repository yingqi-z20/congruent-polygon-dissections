module

public import Rounding.ThickBoxTrip
public import Rounding.CutPath

/-! Lemma D.3 of `families/整格坐标.md`. Move each unfinished coordinate
by one at each lattice step. The lattice step starts in the original
box, so the short graph walk replacing it stays in the thickening.
Only the original box preimage is required to be connected there. -/

@[expose] public section
noncomputable section
namespace Rounding
open Graph
variable {V E : Type} {G : Graph V E} {d B : ℕ}

namespace Charts
variable (C : Charts G d B)

/-- The prescribed short links yield actual signed walks with both
endpoints of every step in the radius-B² neighborhood of the start. -/
theorem short_trip (c x y : V) (h : C.π c y ∈ box (C.π c x) 1) :
    G.BoxTrip (C.π c) (C.π c x) (B^2) B x y := by
  rw [sq]
  exact (C.short c x y h).box_trip _ (C.span c)

/-- A section of the chart marked at the root. Both types of lifts
have length at most B and stay within B² of their starting site. -/
theorem section_trips (c : V) :
    ∃ s : Grid d → V, s 0 = c ∧ (∀ z, C.π c (s z) = z) ∧
      (∀ x, G.BoxTrip (C.π c) (C.π c x) (B^2) B x (s (C.π c x))) ∧
      ∀ z w, w ∈ box z 1 → G.BoxTrip (C.π c) z (B^2) B (s z) (s w) := by
  let s (z : Grid d) := if z = 0 then c else (C.onto c z).choose
  have hs (z : Grid d) : C.π c (s z) = z := by
    unfold s
    split
    · subst z; exact C.origin c
    · exact (C.onto c z).choose_spec
  refine ⟨s,by simp [s],hs,?_,?_⟩
  · intro x
    apply C.short_trip
    rw [hs]
    simp
  · intro z w h
    have ht := C.short_trip c (s z) (s w) (by rw [hs,hs]; exact h)
    rwa [hs] at ht

private theorem next_inside {x y z : Grid d} {r : ℕ} (hx : x ∈ box z r)
    (hy : y ∈ box z r) : Cut.point x y 1 ∈ box z r := by
  apply mem_box.mpr
  intro i
  have h₁ := mem_box.mp hx i
  have h₂ := mem_box.mp hy i
  simp only [Cut.point,Cut.progress,Pi.add_apply,Pi.sub_apply,abs_le] at *
  omega

private theorem next_closer {x y : Grid d} {m : ℕ} (h : y ∈ box x (m+1)) :
    y ∈ box (Cut.point x y 1) m := by
  apply mem_box.mpr
  intro i
  have hi := mem_box.mp h i
  simp only [Cut.point,Cut.progress,Pi.add_apply,Pi.sub_apply,abs_le] at *
  omega

/-- With an upper bound m on the sup distance of the projected points,
only max(1,m) short walks are needed. The case m=0 permits different
vertices in the same fiber. -/
theorem thick_box_of_close (c : V) (z : Grid d) (r : ℕ) (x y : V)
    (hx : C.π c x ∈ box z r) (hy : C.π c y ∈ box z r)
    (m : ℕ) (hm : C.π c y ∈ box (C.π c x) m) :
    G.BoxTrip (C.π c) z (r+B^2) (B * max 1 m) x y := by
  induction m generalizing x with
  | zero =>
    rw [max_eq_left (by decide : 0 ≤ 1),mul_one]
    exact (C.short_trip c x y (mem_box.mpr (fun i => (mem_box.mp hm i).trans (by decide)))).thicken hx
  | succ m ih =>
    rw [max_eq_right (Nat.succ_pos m)]
    by_cases h : m = 0
    · subst m
      rw [Nat.zero_add,mul_one]
      exact (C.short_trip c x y hm).thicken hx
    obtain ⟨u,hu⟩ := C.onto c (Cut.point (C.π c x) (C.π c y) 1)
    have hxu : C.π c u ∈ box (C.π c x) 1 := by
      rw [hu]
      simpa only [Cut.start] using Cut.step (C.π c x) (C.π c y) 0
    have h₁ := (C.short_trip c x u hxu).thicken hx
    have h₂ := ih u (by rw [hu]; exact next_inside hx hy)
      (by rw [hu]; exact next_closer hm)
    rw [max_eq_right (Nat.pos_of_ne_zero h)] at h₂
    rw [Nat.mul_succ,add_comm (B*m) B]
    exact h₁.append h₂

/-- Join arbitrary vertices over the original box, with a uniform length
bound and a trace in the larger box. -/
theorem thick_box (c : V) (z : Grid d) (r : ℕ) (x y : V)
    (hx : C.π c x ∈ box z r) (hy : C.π c y ∈ box z r) :
    ∃ p, G.Trip x y p ∧ p.length ≤ B * max 1 (2*r) ∧
      ∀ e ∈ traceSet p, C.π c (G.src e) ∈ box z (r+B^2) ∧
        C.π c (G.dst e) ∈ box z (r+B^2) := by
  apply C.thick_box_of_close c z r x y hx hy (2*r)
  apply mem_box.mpr
  intro i
  have h₁ := mem_box.mp hx i
  have h₂ := mem_box.mp hy i
  simp only [abs_le] at *
  omega

end Charts


namespace Atlas
variable (A : Atlas G d B)

theorem section_trips (c : V) :
    ∃ s : Grid d → V, s 0 = c ∧ (∀ z, A.π c (s z) = z) ∧
      (∀ x, G.BoxTrip (A.π c) (A.π c x) (B^2) B x (s (A.π c x))) ∧
      ∀ z w, w ∈ box z 1 → G.BoxTrip (A.π c) z (B^2) B (s z) (s w) :=
  A.charts.section_trips c

theorem thick_box (c : V) (z : Grid d) (r : ℕ) (x y : V)
    (hx : A.π c x ∈ box z r) (hy : A.π c y ∈ box z r) :
    ∃ p, G.Trip x y p ∧ p.length ≤ B * max 1 (2*r) ∧
      ∀ e ∈ traceSet p, A.π c (G.src e) ∈ box z (r+B^2) ∧
        A.π c (G.dst e) ∈ box z (r+B^2) :=
  A.charts.thick_box c z r x y hx hy

end Atlas
end Rounding
