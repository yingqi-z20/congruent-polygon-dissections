module

public import Poly.OddHalfBands
public import Poly.Sector

@[expose] public section

/-! The four parts of a single prototype and the three batches of motions.
Conjugation is used in making the prototype. The motions themselves only
rotate and translate. -/

noncomputable section
namespace Poly.OddHalf
open Hepta Set Complex
open scoped ComplexConjugate

variable {n d : ℕ}

/-- The two possible choices for an adjacent unit radius. -/
def side (n : ℕ) (b : Bool) : ℂ := if b then root n else (root n)⁻¹

def chart (n : ℕ) (b : Bool) (p : ℝ × ℝ) : ℂ :=
  p.1 + (p.2 : ℂ) * side n b

/-- The first bit selects triangle (true) or reflected-through-zero
trapezoid (false), the second the side of the real axis. -/
def part (n : ℕ) (j : Bool × Bool) : Set ℂ :=
  if j.1 then chart n j.2 '' halfLayer 0
  else (fun p => -chart n j.2 p) '' halfLayer 2

def prototype (n : ℕ) := ⋃ j, part n j

private theorem cell_iso {P : Set ℂ} (g : Iso) (h : Cell P) : Cell (g '' P) := by
  obtain ⟨⟨V,hV,rfl⟩,hi⟩ := h
  exact ⟨⟨_,hV.image g,iso_hull g V⟩,by rw [← iso_int]; exact hi.image _⟩

private theorem chart_cell (hn : 3 ≤ n) {t : ℝ} (ht : 0 ≤ t) (b : Bool) :
    Cell (chart n b '' halfLayer t) := by
  have h : Cell (chart n true '' halfLayer t) := by
    let i : Fin n := ⟨0,by omega⟩
    let f := secEquiv hn i
    have he : chart n true = f := by
      funext p
      simp [chart, side, f, i]
    rw [he]
    refine ⟨⟨_,(corners_finite t).image f,?_⟩,?_⟩
    · rw [halfLayer_hull ht]
      exact f.toLinearEquiv.toLinearMap.image_convexHull _
    · change (interior (f.toHomeomorph '' halfLayer t)).Nonempty
      rw [← f.toHomeomorph.image_interior]
      exact (halfLayer_thick ht).image _
  cases b
  · have he : chart n false = fun p => conjLIE.toIsometryEquiv (chart n true p) := by
      funext p
      change chart n false p = conj (chart n true p)
      simp [chart, side, inv_eq_conj (show ‖root n‖ = 1 from cis_norm _)]
    rw [he, ← image_image]
    exact cell_iso _ h
  · exact h

theorem part_cell (hn : 3 ≤ n) (j : Bool × Bool) : Cell (part n j) := by
  unfold part
  split
  · exact chart_cell hn le_rfl _
  · change Cell ((fun p => IsometryEquiv.neg ℂ (chart n j.2 p)) '' halfLayer 2)
    rw [← image_image]
    exact cell_iso _ (chart_cell hn (by norm_num) _)

/-- An even-indexed radius of the 2d-gon. -/
def spoke (i : Fin d) : ℂ := (root (2*d) ^ 2) ^ i.val

theorem spoke_norm (i : Fin d) : ‖spoke i‖ = 1 := by
  simp [spoke, norm_pow, root]

def rot (i : Fin d) : Iso :=
  (rotation (⟨spoke i,by
    change spoke i ∈ Metric.sphere (0 : ℂ) 1
    rw [Metric.mem_sphere,dist_zero_right,spoke_norm]⟩ : Circle)).toIsometryEquiv

abbrev Move (d : ℕ) := Fin 3 × Fin d

/-- Rotate around 0, negate then rotate, or translate by 1/3 then rotate. -/
def place (j : Move d) : Iso :=
  if j.1 = 0 then rot j.2
  else if j.1 = 1 then (IsometryEquiv.neg ℂ).trans (rot j.2)
  else (IsometryEquiv.addLeft (1/3 : ℂ)).trans (rot j.2)

@[simp] theorem place_even (i : Fin d) (z : ℂ) : place (0,i) z = spoke i * z := rfl

@[simp] theorem place_odd (i : Fin d) (z : ℂ) : place (1,i) z = spoke i * (-z) := rfl

@[simp] theorem place_slide (i : Fin d) (z : ℂ) : place (2,i) z = spoke i * (1/3 + z) := rfl

theorem place_direct (j : Move d) : ∃ a b : ℂ, ‖a‖ = 1 ∧ ∀ z, place j z = a*z+b := by
  rcases j with ⟨k,i⟩
  fin_cases k
  · exact ⟨_,0,spoke_norm i, fun z => (add_zero (spoke i * z)).symm⟩
  · exact ⟨-spoke i,0,by rw [norm_neg, spoke_norm],fun z => (place_odd i z).trans (by ring)⟩
  · exact ⟨_,spoke i/3,spoke_norm i,fun z => (place_slide i z).trans (by ring)⟩

end Poly.OddHalf
