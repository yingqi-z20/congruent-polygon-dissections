module

public import Poly.Center
public import Poly.DiameterNecessary
public import Poly.Euclidean

@[expose] public section

/-! Complete diameter criterion, including the triangle. The triangle is
special because the negative of its third vertex lies outside the frame. -/

namespace Poly
open Set Hepta
variable {n k : ℕ}

theorem sum_outside_triangle {x y : ℂ} (hx : x ∈ crown 3 1) (hy : y ∈ crown 3 1)
    (hne : x ≠ y) : x+y ∉ frame 3 1 := by
  have h : x^2+x*y+y^2 = 0 := by
    apply (mul_eq_zero.mp (show (x-y)*(x^2+x*y+y^2) = 0 by
      rw [show (x-y)*(x^2+x*y+y^2) = x^3-y^3 by ring]
      exact sub_eq_zero.mpr (Eq.trans hx (Eq.symm hy)))).resolve_left (sub_ne_zero.mpr hne)
  have hv : -(x+y) ∈ crown 3 1 := by
    change (-(x+y))^3 = (1:ℂ)^3
    rw [← show x^3 = (1:ℂ)^3 from hx]
    linear_combination -(2*x+y)*h
  intro hz
  have hu := crown_unit (by decide : 0 < 3) norm_one hv
  rw [norm_neg] at hu
  have hw := unit_crown (by decide : 0 < 3) hz hu
  change (-(x+y))^3 = (1:ℂ)^3 at hv
  change (x+y)^3 = (1:ℂ)^3 at hw
  rw [neg_pow, hw] at hv
  norm_num at hv

theorem Dissection.triangle_diameter_center (D : Dissection 3 k)
    (hd : Metric.diam D.P = Metric.diam (frame 3 1)) :
    ∃ z, ∀ i, D.f i z = 0 := by
  obtain ⟨i,hi⟩ := D.covered (sec_origin_mem (le_refl 3))
  obtain ⟨x,_,y,_,hne,_,hx,hy,h⟩ := D.diameter_placements (by decide) hd i
  refine ⟨(D.f i).symm 0, fun j => ?_⟩
  change D.rel i j 0 = 0
  rcases (h j).2.2.1 with ⟨h₀,_⟩|⟨_,hf⟩
  · exact h₀
  · exfalso
    have hz := D.sub j (D.rel_mem i j hi)
    rw [← hf] at hz
    obtain ⟨z,hz,e⟩ := hz
    have he : x+y-z = 0 := (D.rel i j).injective e
    exact sum_outside_triangle hx hy hne ((sub_eq_zero.mp he).symm ▸ hz)

/-- Existence of a dissection retaining the full diameter is equivalent
to the number of pieces dividing the order of the dihedral group. -/
theorem diameter_iff (hn : 3 ≤ n) :
    (∃ D : Dissection n k, Metric.diam D.P = Metric.diam (frame n 1)) ↔ k ∣ 2*n := by
  rcases Nat.even_or_odd n with he|ho
  · exact even_diameter_iff hn he
  refine ⟨?_,diameter_of_dvd hn⟩
  rintro ⟨D,hd⟩
  by_cases h : n = 3
  · subst n
    obtain ⟨z,hz⟩ := D.triangle_diameter_center hd
    exact D.center_dvd (by decide) hz
  · exact D.diameter_dvd (by obtain ⟨r,hr⟩ := ho; omega) ho hd

/-- The same assertion for the original Euclidean-space definition. -/
theorem retains_iff_dvd (hn : 3 ≤ n) : Retains n k ↔ k ∣ 2*n :=
  (retains_iff (by omega)).trans (diameter_iff hn)

theorem Dissection.strict_diameter (D : Dissection n k) (hn : 3 ≤ n)
    (hk : ¬ k ∣ 2*n) (i : Fin k) :
    Metric.diam (D.part i) < Metric.diam (frame n 1) := by
  refine lt_of_le_of_ne (Metric.diam_mono (D.sub i) (frame_bounded (by omega))) ?_
  rw [D.diam_part]
  exact fun he => hk ((diameter_iff hn).mp ⟨D,he⟩)

theorem Cuts.strict_diameter {P : Set Plane} {f : Fin k → (Plane ≃ᵢ Plane)}
    (h : Cuts n P f) (hn : 3 ≤ n) (hk : ¬ k ∣ 2*n) (i : Fin k) :
    Metric.diam (f i '' P) < Metric.diam (polygon n) := by
  have hp : 0 < n := by omega
  let D := h.dissection hp
  have hl := D.strict_diameter hn hk i
  rw [D.diam_part, ← coords_polygon hp, coords.diam_image] at hl
  change Metric.diam (coords '' P) < _ at hl
  rw [(f i).diam_image]
  rwa [coords.diam_image] at hl

end Poly
