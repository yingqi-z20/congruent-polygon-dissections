import Rounding.Parent
import Poly.Euclidean

/-!
External interface check. This file is compiled only when the previous
Poly and Hepta libraries are available. The independent proof of the
criterion never imports either of them.
-/

open Set
namespace Rounding.Tiling
variable {n k : ℕ} {Q : Set ℂ}

theorem polygons_iff_region : Polygons Q ↔ Hepta.Region Q := by
  constructor
  · rintro ⟨K,hK,hc,he⟩
    exact ⟨K,hK,fun C h => ⟨(hc C h).1,(hc C h).2⟩,he⟩
  · rintro ⟨K,hK,hc,he⟩
    exact ⟨K,hK,fun C h => ⟨(hc C h).finite,(hc C h).thick⟩,he⟩

theorem dissects_iff_splits : Dissects (Hepta.frame n 1) k ↔ Poly.Splits n k := by
  constructor
  · rintro ⟨Q,e,hq,h⟩
    exact ⟨⟨Q,e,polygons_iff_region.mp h.polygons,hq,h.cover,h.disjoint⟩⟩
  · rintro ⟨D⟩
    exact ⟨D.P,D.f,D.thick,polygons_iff_region.mpr D.shape,D.cover,D.apart,fun _ => D.thick⟩

/-- Includes the change to the Euclidean plane and the list-of-vertices definition. -/
theorem dissects_iff_admits (hn : 0 < n) : Dissects (Hepta.frame n 1) k ↔ Poly.Admits n k :=
  dissects_iff_splits.trans (Poly.splits_iff_admits hn)

#print axioms polygons_iff_region
#print axioms dissects_iff_admits

end Rounding.Tiling
