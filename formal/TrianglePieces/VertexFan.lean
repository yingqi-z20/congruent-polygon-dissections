module

public import TrianglePieces.Diagram
public import Poly.WindingTile
public import Poly.WindingTileFrame

@[expose] public section

/-! The fan from the vertex 1. The two end edges give degenerate terms
in the boundary sum only. The tiling itself has exactly n - 2 cells. -/
noncomputable section
namespace Poly.Pieces
open Set Hepta Complex Winding
open scoped Classical

variable {n : ℕ}

private theorem det_score (L : ℂ →ₗ[ℝ] ℝ) (d v w : ℂ) :
    det d v * L w = det d w * L v - det v w * L d := by
  have e : det d v • w = det d w • v - det v w • d := by
    apply Complex.ext <;> simp [det] <;> ring
  simpa only [map_smul, map_sub, smul_eq_mul] using congrArg L e

theorem vertex_pos (hn : 3 ≤ n) (i : Fin (n-2)) :
    0 < det (root n ^ (1+i.val) - 1) (root n ^ (1+i.val+1) - 1) := by
  have hp : 0 < n := by omega
  let j := 1+i.val
  let q := root n ^ j
  have hq : q ≠ 0 := pow_ne_zero _ (sec_root_ne n)
  have hv (u : ℕ) (hu : 0 < u) (hu' : u < n) : (1:ℂ) ≠ root n ^ u := by
    intro he
    have := (root_primitive hp).pow_inj hp hu' ((pow_zero _).trans he)
    omega
  have hs := secScore_strict hn (sec_vertex hp j) (show (1:ℂ) ∈ crown n 1 from rfl)
    (hv j (by unfold j; omega) (by unfold j; omega))
    (by rw [← pow_succ]; exact hv _ (by omega) (by unfold j; omega))
  let L := secScore n q
  let d := q*root n-q
  have hd : L d = 0 := by
    rw [show d = q*root n-q from rfl, map_sub, secScore_right hq, secScore_left hq, sub_self]
  have hw : L (-q) < 0 := by
    rw [map_neg, secScore_left hq]
    linarith [(sec_root_re_bounds hn).1]
  have hv' : L (1-q) < 0 := by
    rw [map_sub, secScore_left hq]
    exact sub_neg.mpr hs
  have hd' : 0 < det d (-q) := by
    unfold d
    rw [← zero_sub q, det_rotate, sub_zero, sub_zero]
    simpa only [one_mul, pow_succ] using
      fan_pos hn (show (1:ℂ) ≠ 0 from one_ne_zero) ⟨j, by unfold j; omega⟩
  have e := det_score L d (1-q) (-q)
  rw [hd, mul_zero, sub_zero] at e
  rw [pow_succ, ← det_rotate]
  exact pos_of_mul_neg_left (e.trans_lt (mul_neg_of_pos_of_neg hd' hv')) hw.le

private theorem reverse_edge (z a b : ℂ) : edge z b a = -edge z a b := by
  have h (d x : ℂ) : Winding.weight z (-d) x = Winding.weight z d x := by
    have he : (-d).re * det (-d) (z-x) = d.re * det d (z-x) := by
      simp only [det,neg_re,neg_im]
      ring
    rw [Winding.weight,Winding.weight,he]
  rw [Winding.edge,Winding.edge,← neg_sub b a,h,h,neg_sub]

private theorem trim_sum (hn : 3 ≤ n) (f : ℕ → ℤ) (h0 : f 0 = 0) (hl : f (n-1) = 0) :
    ∑ i : Fin (n-2), f (1+i.val) = ∑ i : Fin n, f i.val := by
  rw [Fin.sum_univ_eq_sum_range (fun i => f (1+i)), Fin.sum_univ_eq_sum_range f]
  conv_rhs => rw [show n = n-1+1 by omega, Finset.sum_range_succ, hl, add_zero,
    show n-1 = n-2+1 by omega, Finset.sum_range_succ',h0,add_zero]
  simp_rw [Nat.add_comm 1]

theorem vertex_fan (hn : 3 ≤ n) : Tiling (frame n 1)
    (fun i : Fin (n-2) => TriGrid.tri 1 (root n^(1+i.val)) (root n^(1+i.val+1))) := by
  refine Winding.flat (fun _ : Fin (n-2) => 1) (fun i => root n^(1+i.val))
    (fun i => root n^(1+i.val+1)) (fun _ : Fin n => 0) (fun i => 1*root n^i.val)
    (fun i => 1*root n^(i.val+1)) (vertex_pos hn) (fan_pos_zero hn one_ne_zero)
    (frame_fan hn one_ne_zero) ?_
  intro z
  let v (j : ℕ) := root n ^ j
  let f (j : ℕ) := edge z 1 (v j) + edge z (v j) (v (j+1)) + edge z (v (j+1)) 1
  have h0 : v 0 = 1 := pow_zero _
  have hl : v n = 1 := (root_primitive (show 0 < n by omega)).pow_eq_one
  have he : edge z 1 1 = 0 := by simp [Winding.edge]
  have h₀ : f 0 = 0 := by
    unfold f
    rw [h0, he, reverse_edge z 1 (v (0+1))]
    abel
  have h₁ : f (n-1) = 0 := by
    unfold f
    rw [show n-1+1 = n by omega,hl,he,reverse_edge z 1 (v (n-1))]
    abel
  rw [fan_boundary hn]
  simp only [one_mul]
  change (∑ i : Fin (n-2), f (1+i.val)) = ∑ i : Fin n, edge z (v i.val) (v (i.val+1))
  rw [trim_sum hn f h₀ h₁]
  have hf (j : ℕ) : f j = (edge z 1 (v j) - edge z 1 (v (j+1))) + edge z (v j) (v (j+1)) := by
    unfold f
    rw [reverse_edge z 1 (v (j+1))]
    abel
  simp_rw [hf]
  rw [Finset.sum_add_distrib, Fin.sum_univ_eq_sum_range
    (fun i => edge z 1 (v i) - edge z 1 (v (i+1))),
    Finset.sum_range_sub' (fun i => edge z 1 (v i)), h0, hl, sub_self, zero_add]

end Poly.Pieces
