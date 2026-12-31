module

public import Poly.HexPlaneCoords
public import Poly.HexGridBasic

@[expose] public section

/-!
# The tiling by unit triangles

Each coordinate of the scaled centroid selects a closed interval of length
one. Three such intervals specify a triangle. On the full plane, take the
integer parts of the first two coordinates and choose the side of the
diagonal. For the finite hexagon the strict inequalities suffice, since
the resulting union is closed.
-/

noncomputable section
namespace Poly.HexPlane
open Set HexGrid

def slab (k : ℤ) : Set ℝ := Icc ((k / 3 : ℤ) : ℝ) (((k / 3 : ℤ) : ℝ) + 1)

/-- Closed unit triangle with scaled centroid labelled by `p`. -/
def triangle (p : Site) : Set ℂ :=
  X ⁻¹' slab p.1 ∩ (Y ⁻¹' slab p.2 ∩ Z ⁻¹' slab (-p.1-p.2))

theorem triangle_closed (p : Site) : IsClosed (triangle p) :=
  (isClosed_Icc.preimage X.continuous).inter
    ((isClosed_Icc.preimage Y.continuous).inter (isClosed_Icc.preimage Z.continuous))

theorem triangle_interior (p : Site) : interior (triangle p) =
    X ⁻¹' interior (slab p.1) ∩
      (Y ⁻¹' interior (slab p.2) ∩ Z ⁻¹' interior (slab (-p.1-p.2))) := by
  simp only [triangle, interior_inter, X.interior_preimage X_surj, Y.interior_preimage Y_surj,
    Z.interior_preimage Z_surj]

private theorem slab_unique {k l : ℤ} {x : ℝ}
    (hk : x ∈ interior (slab k)) (hl : x ∈ interior (slab l)) :
    k / 3 = l / 3 := by
  rw [slab, interior_Icc, mem_Ioo] at hk hl
  have h : k/3 < l/3 + 1 := by exact_mod_cast hk.1.trans hl.2
  have h' : l/3 < k/3 + 1 := by exact_mod_cast hl.1.trans hk.2
  omega

theorem triangle_unique {p q : Site} {z : ℂ} (hp : valid p) (hq : valid q)
    (hz : z ∈ interior (triangle p)) (hw : z ∈ interior (triangle q)) : p = q := by
  rw [triangle_interior] at hz hw
  have hx := slab_unique hz.1 hw.1
  have hy := slab_unique hz.2.1 hw.2.1
  have hz' := slab_unique hz.2.2 hw.2.2
  have rem (u : Site) (h : valid u) :
      u.1 % 3 = -(u.1 / 3) - (u.2 / 3) - ((-u.1-u.2) / 3) := by
    unfold valid at h
    rcases (show u.1 % 3 = 1 ∨ u.1 % 3 = 2 by omega) with e | e <;> omega
  have h₁ := rem p hp
  have h₂ := rem q hq
  unfold valid at hp hq
  apply Prod.ext <;> omega

private theorem slab_bound {s : ℕ} {k : ℤ} (hk : |k| < 3 * (s : ℤ)) :
    slab k ⊆ Icc (-(s:ℝ)) s := by
  rw [abs_lt] at hk
  apply Icc_subset_Icc
  · exact_mod_cast (show -(s:ℤ) ≤ k / 3 by omega)
  · exact_mod_cast (show k / 3 + 1 ≤ (s:ℤ) by omega)

theorem triangle_subset {s : ℕ} {p : Site} (h : board s p) : triangle p ⊆ H s := by
  have h' : |-p.1 - p.2| < 3 * (s:ℤ) := by
    rw [show -p.1 - p.2 = -(p.1 + p.2) by ring, abs_neg]
    exact h.2.2.2
  exact fun _ hz => ⟨slab_bound h.2.1 hz.1, slab_bound h.2.2.1 hz.2.1, slab_bound h' hz.2.2⟩

theorem triangle_exists (z : ℂ) : ∃ p : Site, valid p ∧ z ∈ triangle p := by
  let a := ⌊X z⌋
  let b := ⌊Y z⌋
  have hx : (a:ℝ) ≤ X z := Int.floor_le _
  have hy : (b:ℝ) ≤ Y z := Int.floor_le _
  have hx' : X z < (a:ℝ) + 1 := Int.lt_floor_add_one _
  have hy' : Y z < (b:ℝ) + 1 := Int.lt_floor_add_one _
  rcases le_total (X z + Y z) ((a:ℝ) + b + 1) with h | h
  · refine ⟨(3*a+1,3*b+1),by unfold valid; dsimp; omega,?_⟩
    have ha : (3*a+1) / 3 = a := by omega
    have hb : (3*b+1) / 3 = b := by omega
    have hc : (-(3*a+1)-(3*b+1)) / 3 = -a-b-1 := by omega
    simp only [triangle, mem_inter_iff, mem_preimage, slab, mem_Icc, ha, hb, hc, Z_eq]
    push_cast
    exact ⟨⟨hx,hx'.le⟩, ⟨hy,hy'.le⟩, by linarith, by linarith⟩
  · refine ⟨(3*a+2,3*b+2),by unfold valid; dsimp; omega,?_⟩
    have ha : (3*a+2) / 3 = a := by omega
    have hb : (3*b+2) / 3 = b := by omega
    have hc : (-(3*a+2)-(3*b+2)) / 3 = -a-b-2 := by omega
    simp only [triangle, mem_inter_iff, mem_preimage, slab, mem_Icc, ha, hb, hc, Z_eq]
    push_cast
    exact ⟨⟨hx,hx'.le⟩, ⟨hy,hy'.le⟩, by linarith, by linarith⟩

private theorem slab_inside {s : ℕ} {k : ℤ} {x : ℝ} (hk : k % 3 ≠ 0)
    (hx : x ∈ slab k) (h : x ∈ Ioo (-(s:ℝ)) s) : |k| < 3 * (s:ℤ) := by
  have h₁ : -(s:ℤ) < k / 3 + 1 := by exact_mod_cast h.1.trans_le hx.2
  have h₂ : k / 3 < (s:ℤ) := by exact_mod_cast hx.1.trans_lt h.2
  rw [abs_lt]
  omega

theorem triangle_board {s : ℕ} {p : Site} {z : ℂ} (hp : valid p)
    (hz : z ∈ triangle p) (hh : z ∈ interior (H s)) : board s p := by
  rw [H_interior] at hh
  have hx := slab_inside hp.2 hz.1 hh.1
  have hy := slab_inside (show p.2 % 3 ≠ 0 by rw [← hp.1]; exact hp.2) hz.2.1 hh.2.1
  have h : (-p.1 - p.2) % 3 ≠ 0 := by unfold valid at hp; omega
  have hw := slab_inside h hz.2.2 hh.2.2
  rw [show -p.1 - p.2 = -(p.1 + p.2) by ring, abs_neg] at hw
  exact ⟨hp,hx,hy,hw⟩

theorem board_finite (s : ℕ) : {p : Site | board s p}.Finite := by
  have h := Set.finite_Ioo (-(3 * (s:ℤ))) (3 * s)
  exact (h.prod h).subset fun _ hp => ⟨abs_lt.mp hp.2.1, abs_lt.mp hp.2.2.1⟩

/-- All cells inside the hexagon cover the closed region with disjoint interiors. -/
theorem triangular_tiling (s : ℕ) (hs : 0 < s) :
    Tiling (H s) (fun p : {p : Site // board s p} => triangle p.val) := by
  constructor
  · let _ := (board_finite s).to_subtype
    apply Set.Subset.antisymm
    · exact iUnion_subset fun p => triangle_subset p.property
    · have closed : IsClosed (⋃ p : {p : Site // board s p}, triangle p.val) :=
        isClosed_iUnion_of_finite fun _ => triangle_closed _
      rw [← H_closure (by exact_mod_cast hs : 0 < (s:ℝ)), closed.closure_subset_iff]
      intro z hz
      obtain ⟨p,hp,hw⟩ := triangle_exists z
      exact mem_iUnion.mpr ⟨⟨p,triangle_board hp hw hz⟩,hw⟩
  · intro p q h
    exact disjoint_left.mpr fun _ hp hq => h (Subtype.ext
      (triangle_unique p.property.1 q.property.1 hp hq))

end Poly.HexPlane
