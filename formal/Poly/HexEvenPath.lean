module

public import Poly.HexEven

@[expose] public section

/-!
# Connectivity in the even construction

Two chains of closed triangles meet at the origin. For one chain only
point contact is needed. Connectedness here concerns the closed part.
-/

noncomputable section
namespace Poly.HexEven
open Set Hepta HexPlane HexGrid HexPacking

variable {m : ℕ}

def part (m : ℕ) : Set ℂ := ⋃ u, triangle (tile (m := m) u)

def joint (b : Bool) (t : ℕ) : ℂ :=
  E (↑(if b then (t:ℤ) else 0), ↑(if b then -(t:ℤ) else (t:ℤ)))

theorem path (u : Fin 3 × Fin m) : IsPathConnected (triangle (tile u)) := by
  obtain ⟨g,h⟩ := unit_at (legal u)
  rw [← h]
  have hs := sector_cell (by decide : 3 ≤ 6) 0
  exact (hs.body.convex.isPathConnected
    (hs.thick.mono interior_subset)).image (motion g).continuous

theorem mem_integer (p : Site) (x y : ℤ) :
    E (x,y) ∈ triangle p ↔
      p.1/3 ≤ x ∧ x ≤ p.1/3 + 1 ∧ p.2/3 ≤ y ∧ y ≤ p.2/3 + 1 ∧
      (-p.1-p.2)/3 ≤ -x-y ∧ -x-y ≤ (-p.1-p.2)/3 + 1 := by
  simp only [triangle, mem_inter_iff, mem_preimage, X_E, Y_E, Z_E, slab, mem_Icc,
    and_assoc]
  norm_cast

theorem joint_start (c : Fin 3) (j : Fin m) :
    joint (decide (c = 2)) j ∈ triangle (tile (c,j)) := by
  rw [joint,mem_integer]
  fin_cases c <;> simp [tile] <;> omega

theorem joint_step (b : Bool) (j : Fin m) :
    joint b (j.val + 1) ∈ triangle (tile (if b then 2 else 1,j)) := by
  rw [joint,mem_integer]
  cases b <;> simp [tile] <;> omega

theorem reach (hm : 0 < m) (b : Bool) (l : ℕ) (hl : l ≤ m) :
    JoinedIn (part m) 0 (joint b l) := by
  induction l with
  | zero =>
    have h : (0:ℂ) ∈ part m := by
      refine mem_iUnion.mpr ⟨(0,⟨0,hm⟩),?_⟩
      simpa [joint, show E (0,0) = 0 from map_zero E] using joint_start 0 (⟨0,hm⟩ : Fin m)
    have hz : joint b 0 = 0 := by simp [joint]
    rw [hz]
    exact JoinedIn.refl h
  | succ l ih =>
    let j : Fin m := ⟨l,hl⟩
    let c : Fin 3 := if b then 2 else 1
    have he : decide (c = 2) = b := by cases b <;> decide
    have hs := joint_start c j
    rw [he] at hs
    exact (ih (by omega)).trans
      (((path (c,j)).joinedIn _ hs _ (joint_step b j)).mono (subset_iUnion (fun u => triangle (tile u)) (c,j)))

theorem connected (hm : 0 < m) : IsPathConnected (part m) := by
  refine ⟨0,(reach hm false 0 (by omega)).mem.1, ?_⟩
  intro z hz
  obtain ⟨⟨c,j⟩,hj⟩ := mem_iUnion.mp hz
  exact (reach hm (decide (c = 2)) j j.isLt.le).trans
    (((path (c,j)).joinedIn _ (joint_start c j) z hj).mono
      (subset_iUnion (fun u => triangle (tile u)) (c,j)))

theorem witness (hm : 0 < m) : ∃ D : Dissection 6 (2*m),
    D.P = shrink m (part m) ∧ IsPathConnected D.P := by
  obtain ⟨D,hd⟩ := (fits m).witness (k := 2*m) hm (by simp) (by simp; ring)
  refine ⟨D,hd,?_⟩
  rw [hd]
  exact (connected hm).image (continuous_const.mul continuous_id)

end Poly.HexEven

namespace Poly

theorem hexagon_even_connected {m : ℕ} (hm : 0 < m) :
    ∃ D : Dissection 6 (2*m), IsPathConnected D.P := by
  obtain ⟨D,_,hc⟩ := HexEven.witness hm
  exact ⟨D,hc⟩

end Poly
