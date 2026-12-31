module

public import Rounding.MetricLink

@[expose] public section

/-! Existence of connecting paths and of a shortest-link atlas. -/

noncomputable section
namespace Rounding
open scoped Classical

variable {V E : Type} {G : Graph V E} {d B : ℕ}

namespace Charts

/-- Advance each coordinate towards the target by one if it has not arrived.
Thus all coordinates can advance in the same graph segment. -/
private def nextPoint (u v : Grid d) : Grid d := fun i =>
  if u i < v i then u i + 1 else if v i < u i then u i - 1 else u i

private theorem next_mem (u v : Grid d) : nextPoint u v ∈ box u 1 := by
  apply mem_box.mpr
  intro i
  rw [abs_le]
  unfold nextPoint
  split_ifs <;> omega

private theorem next_close {u v : Grid d} {m : ℕ} (h : v ∈ box u (m+1)) :
    v ∈ box (nextPoint u v) m := by
  apply mem_box.mpr
  intro i
  have hi := abs_le.mp (mem_box.mp h i)
  rw [abs_le]
  unfold nextPoint
  split_ifs <;> omega

variable (C : Charts G d B)

theorem link_of_box (c x y : V) (m : ℕ) (h : C.π c y ∈ box (C.π c x) m) :
    G.Link x y (B*(m+1)) := by
  induction m generalizing x with
  | zero =>
    rw [zero_add,mul_one]
    apply C.short c x y
    exact mem_box.mpr fun i => (mem_box.mp h i).trans (by decide)
  | succ m ih =>
    obtain ⟨z,hz⟩ := C.onto c (nextPoint (C.π c x) (C.π c y))
    have h₁ := C.short c x z (by rw [hz]; exact next_mem _ _)
    have h₂ := ih z (by rw [hz]; exact next_close h)
    rw [Nat.mul_succ, add_comm]
    exact h₁.trans h₂

include C in
theorem connected (x y : V) : ∃ k, G.Link x y k := by
  let f (i : Fin d) := (C.π x y i - C.π x x i).natAbs
  refine ⟨_, C.link_of_box x x y (Finset.univ.sup f) (mem_box.mpr ?_)⟩
  intro i
  have h : f i ≤ Finset.univ.sup f := Finset.le_sup (Finset.mem_univ i)
  simpa only [f,Int.natCast_natAbs] using Int.ofNat_le.mpr h

def dist (x y : V) : ℕ := Nat.find (C.connected x y)

theorem dist_link (x y : V) : G.Link x y (C.dist x y) :=
  Nat.find_spec (C.connected x y)

theorem dist_le {x y : V} {n : ℕ} (h : G.Link x y n) : C.dist x y ≤ n :=
  Nat.find_min' (C.connected x y) h

theorem dist_symm (x y : V) : C.dist x y = C.dist y x :=
  le_antisymm (C.dist_le (C.dist_link y x).symm) (C.dist_le (C.dist_link x y).symm)

/-- The supplied short links and grid charts witness both comparison inequalities
for the actual graph distance. -/
def atlas : Atlas G d B where
  ρ := C.dist
  π := C.π
  geom := {
    pos := C.pos
    refl := fun x => Nat.eq_zero_of_le_zero (C.dist_le (.refl G x 0))
    symm := C.dist_symm
    tri := fun x y z => C.dist_le ((C.dist_link x y).trans (C.dist_link y z))
    origin := C.origin
    upper := fun c x y => (C.dist_link x y).grid_bound (C.π c) (C.span c)
    lower := fun c x y m h => C.dist_le (C.link_of_box c x y m h)
  }
  hop := fun e => C.dist_le (.edge e)
  onto := C.onto
  short := C.short
  fiber := C.fiber
  mem_fiber := C.mem_fiber
  fiber_card := C.fiber_card
  star := C.star
  mem_star := C.mem_star
  degree := C.degree

theorem le_iff_link (x y : V) (k : ℕ) : C.atlas.ρ x y ≤ k ↔ G.Link x y k :=
  ⟨fun h => (C.dist_link x y).mono h, fun h => C.dist_le h⟩

theorem zero_iff (x y : V) : C.atlas.ρ x y = 0 ↔ x = y := by
  rw [← Nat.le_zero,C.le_iff_link,Graph.Link]

end Charts

namespace Atlas

variable (A : Atlas G d B)

theorem le_shortest (x y : V) : A.ρ x y ≤ A.charts.atlas.ρ x y :=
  A.le_of_link (A.charts.dist_link x y)

end Atlas
end Rounding
