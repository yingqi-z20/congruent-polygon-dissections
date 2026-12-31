module

public import Rounding.Atlas

@[expose] public section

/-! The chart assumptions on one component, before any choice of a distance. -/

noncomputable section
namespace Rounding
open scoped Classical

variable {V E : Type} {G : Graph V E} {d B : ℕ}

structure Charts (G : Graph V E) (d B : ℕ) where
  pos : 1 ≤ B
  π : V → V → Grid d
  origin : ∀ c, π c c = 0
  onto : ∀ c, Function.Surjective (π c)
  span : ∀ c e, π c (G.dst e) ∈ box (π c (G.src e)) B
  short : ∀ c x y, π c y ∈ box (π c x) 1 → G.Link x y B
  fiber : V → Grid d → Finset V
  mem_fiber : ∀ c z x, x ∈ fiber c z ↔ π c x = z
  fiber_card : ∀ c z, (fiber c z).card ≤ B
  star : V → Finset E
  mem_star : ∀ x e, e ∈ star x ↔ G.src e = x ∨ G.dst e = x
  degree : ∀ x, (star x).card ≤ B

structure Chart (G : Graph V E) (d B : ℕ) where
  pos : 1 ≤ B
  π : V → Grid d
  onto : Function.Surjective π
  span : ∀ e, π (G.dst e) ∈ box (π (G.src e)) B
  short : ∀ x y, π y ∈ box (π x) 1 → G.Link x y B
  fiber : Grid d → Finset V
  mem_fiber : ∀ z x, x ∈ fiber z ↔ π x = z
  fiber_card : ∀ z, (fiber z).card ≤ B
  star : V → Finset E
  mem_star : ∀ x e, e ∈ star x ↔ G.src e = x ∨ G.dst e = x
  degree : ∀ x, (star x).card ≤ B

/-- A global chart gives a rooted family by subtracting the coordinate of each root. -/
def Chart.charts (C : Chart G d B) : Charts G d B where
  pos := C.pos
  π c x := C.π x - C.π c
  origin c := sub_self _
  onto c z := by
    obtain ⟨x,hx⟩ := C.onto (z + C.π c)
    exact ⟨x,sub_eq_iff_eq_add.mpr hx⟩
  span c e := by
    simpa only [mem_box,Pi.sub_apply,sub_sub_sub_cancel_right] using C.span e
  short c x y h := C.short x y (by
    simpa only [mem_box,Pi.sub_apply,sub_sub_sub_cancel_right] using h)
  fiber c z := C.fiber (z + C.π c)
  mem_fiber c z x := by rw [C.mem_fiber,sub_eq_iff_eq_add]
  fiber_card c z := C.fiber_card _
  star := C.star
  mem_star := C.mem_star
  degree := C.degree

/-- Forget a supplied distance, preserving all rooted chart data. -/
def Atlas.charts (A : Atlas G d B) : Charts G d B where
  pos := A.geom.pos
  π := A.π
  origin := A.geom.origin
  onto := A.onto
  span := A.span
  short := A.short
  fiber := A.fiber
  mem_fiber := A.mem_fiber
  fiber_card := A.fiber_card
  star := A.star
  mem_star := A.mem_star
  degree := A.degree

end Rounding
