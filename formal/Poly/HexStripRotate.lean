module

public import Poly.HexStripWinding

@[expose] public section

/-! A rotational family of swept strips, built from successive vectors
of a regular polygon. The two long polygonal paths telescope across
neighbouring copies, leaving only the final two boundary edges per copy. -/

noncomputable section
namespace Poly.HexStrip.Rotating
open Set Hepta Complex

variable {n m : ℕ} {w : ℂ}

/-- Starting at direction i, sum j consecutive vectors. -/
def point (n : ℕ) (w : ℂ) (i j : ℕ) : ℂ :=
  root n ^ i * ((∑ k ∈ Finset.range j, root n ^ k) * w)

def leg (n : ℕ) (w : ℂ) (i j : ℕ) : ℂ :=
  point n w (i+1) (j+1) - point n w (i+1) j

@[simp] theorem point_zero (n : ℕ) (w : ℂ) (i : ℕ) : point n w i 0 = 0 := by
  simp [point]

theorem point_period (hn : 0 < n) (w : ℂ) (j : ℕ) : point n w n j = point n w 0 j := by
  rw [point,point,(root_primitive hn).pow_eq_one,pow_zero]

theorem point_shift (n : ℕ) (w : ℂ) (i j : ℕ) :
    point n w (i+1) j + root n^i*w = point n w i (j+1) := by
  rw [point,point,pow_succ,geom_sum_succ]
  ring

theorem leg_eq (n : ℕ) (w : ℂ) (i j : ℕ) :
    leg n w i j = root n ^ (j+1) * (root n ^ i * w) := by
  rw [leg,point,point,geom_sum_succ',pow_succ,pow_succ]
  ring

theorem leg_pos (hn : 3 ≤ n) (hm : 2*m < n) (hw : w ≠ 0)
    (i : ℕ) (j : Fin m) :
    0 < height (root n^i*w) (leg n w i j.val) := by
  change 0 < (leg n w i j.val / (root n^i*w)).im
  rw [leg_eq,mul_div_cancel_right₀ _ (mul_ne_zero (pow_ne_zero _ (sec_root_ne n)) hw),
    root_pow,cis,exp_ofReal_mul_I_im]
  have hn' : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have he : (n:ℝ)*step n = 2*Real.pi := mul_div_cancel₀ _ hn'.ne'
  have hs : 0 < step n := div_pos (by positivity) hn'
  have hj : ((2*(j.val+1):ℕ):ℝ)*step n < (n:ℝ)*step n :=
    mul_lt_mul_of_pos_right (by exact_mod_cast (show 2*(j.val+1) < n by omega)) hs
  push_cast at hj ⊢
  exact Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith)

private def rail (n : ℕ) (w z : ℂ) (i j : ℕ) : ℤ :=
  Winding.edge z (point n w i j) (point n w i (j+1))

private def across (n : ℕ) (w z : ℂ) (i j : ℕ) : ℤ :=
  Winding.edge z (point n w (i+1) j) (point n w i (j+1))

private theorem boundary_eq (n : ℕ) (w z : ℂ) (i j : ℕ) :
    boundary z (point n w (i+1) j) (root n^i*w) (leg n w i j) =
      across n w z i j - across n w z i (j+1) +
      (rail n w z i (j+1) - rail n w z (i+1) j) := by
  have h₁ : point n w (i+1) j + leg n w i j = point n w (i+1) (j+1) := add_sub_cancel ..
  have h₂ : point n w (i+1) j + root n^i*w + leg n w i j = point n w i (j+1+1) := by
    rw [add_right_comm,h₁,point_shift]
  rw [boundary,h₂,h₁,point_shift,across,across,rail,rail,
    Winding.edge_rev z (point n w i (j+1+1)) (point n w (i+1) (j+1)),
    Winding.edge_rev z (point n w (i+1) (j+1)) (point n w (i+1) j)]
  ring

theorem shift_sum (f : ℕ → ℤ) (h : f n = f 0) :
    ∑ i ∈ Finset.range n, f (i+1) = ∑ i ∈ Finset.range n, f i := by
  rw [← sub_eq_zero,← Finset.sum_sub_distrib,Finset.sum_range_sub,h,sub_self]

theorem boundary_sum (hn : 0 < n) (m : ℕ) (w z : ℂ) :
    (∑ i ∈ Finset.range n, ∑ j ∈ Finset.range m,
      boundary z (point n w (i+1) j) (root n^i*w) (leg n w i j)) =
    ∑ i ∈ Finset.range n, (Winding.edge z (point n w i m) (point n w i (m+1)) +
      Winding.edge z (point n w i (m+1)) (point n w (i+1) m)) := by
  have e (i : ℕ) :
      (∑ j ∈ Finset.range m,
        boundary z (point n w (i+1) j) (root n^i*w) (leg n w i j)) =
      across n w z i 0 - across n w z i m + ((∑ j ∈ Finset.range m, rail n w z i (j+1)) -
        ∑ j ∈ Finset.range m, rail n w z (i+1) j) := by
    simp_rw [boundary_eq]
    rw [Finset.sum_add_distrib,Finset.sum_range_sub',Finset.sum_sub_distrib]
  have per : (∑ j ∈ Finset.range m, rail n w z n j) =
      ∑ j ∈ Finset.range m, rail n w z 0 j := by
    simp only [rail,point_period hn]
  simp_rw [e]
  rw [Finset.sum_add_distrib,Finset.sum_sub_distrib (fun i => ∑ j ∈ Finset.range m,
    rail n w z i (j+1)),shift_sum (fun i => ∑ j ∈ Finset.range m, rail n w z i j) per,
    ← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_sub_distrib,Finset.sum_range_sub,across,across,rail,rail,
    point_zero,point_zero,Winding.edge_rev z (point n w (i+1) m) (point n w i (m+1))]
  ring

/-- Rotation taking the initial strip to the i-th one. -/
def spin (hn : 0 < n) (i : ℕ) : Iso where
  toEquiv := (Homeomorph.mulLeft₀ (root n ^ i) (pow_ne_zero _ (sec_root_ne n))).toEquiv
  isometry_toFun := by
    apply Isometry.of_dist_eq
    intro x y
    change dist (root n^i*x) (root n^i*y) = _
    rw [dist_eq_norm,dist_eq_norm,← mul_sub,norm_mul,
      norm_eq_one_of_pow_eq_one (root_pow_n hn i) hn.ne',one_mul]

theorem spin_apply (hn : 0 < n) (i : ℕ) (z : ℂ) : spin hn i z = root n^i*z := rfl

private theorem spin_tile (hn : 0 < n) (i j : ℕ) (w : ℂ) :
    spin hn i '' para (point n w 1 j) w (leg n w 0 j) =
      para (point n w (i+1) j) (root n^i*w) (leg n w i j) := by
  have eq (a b : ℝ) :
      spin hn i (point n w 1 j + a • w + b • leg n w 0 j) =
        point n w (i+1) j + a • (root n^i*w) + b • leg n w i j := by
    rw [spin_apply,point,point,leg_eq,leg_eq,pow_zero,one_mul,pow_one,pow_succ]
    simp only [real_smul]
    ring
  ext z
  constructor
  · rintro ⟨_,⟨a,ha,b,hb,rfl⟩,rfl⟩
    exact ⟨a,ha,b,hb,eq a b⟩
  · rintro ⟨a,ha,b,hb,rfl⟩
    exact ⟨_,⟨a,ha,b,hb,rfl⟩,eq a b⟩

/-- It suffices to identify the two uncancelled edges of each copy. -/
theorem construct_tiling {d : ℕ} (hd : 3 ≤ d) (hn : 3 ≤ n)
    (h : 2*m < n) (hw : w ≠ 0)
    (he : ∀ z : ℂ, (∑ i ∈ Finset.range n, (Winding.edge z (point n w i m)
      (point n w i (m+1)) + Winding.edge z (point n w i (m+1)) (point n w (i+1) m))) =
      ∑ i ∈ Finset.range d, Winding.edge z (root d^i) (root d^(i+1))) :
    Tiling (frame d 1) (fun t : Fin n × Fin m =>
      spin (show 0 < n by omega) t.1.val '' para (point n w 1 t.2.val) w (leg n w 0 t.2.val)) := by
  have hn' : 0 < n := by omega
  simp_rw [spin_tile]
  refine tiling (ι := Fin n × Fin m) hd (fun t => point n w (t.1.val+1) t.2.val) (fun t => root n^t.1.val*w)
    (fun t => leg n w t.1.val t.2.val) (fun _ => mul_ne_zero (pow_ne_zero _ (sec_root_ne n)) hw)
    (fun t => leg_pos hn h hw _ t.2) ?_
  intro z
  rw [Fintype.sum_prod_type]
  let F (i j : ℕ) := boundary z (point n w (i+1) j) (root n^i*w) (leg n w i j)
  let G (i : ℕ) := Winding.edge z (root d^i) (root d^(i+1))
  change (∑ i : Fin n, ∑ j : Fin m, F i.val j.val) = ∑ i : Fin d, G i.val
  rw [Fin.sum_univ_eq_sum_range (fun i => ∑ j : Fin m, F i j.val),Fin.sum_univ_eq_sum_range G]
  simp_rw [fun i => Fin.sum_univ_eq_sum_range (F i) m]
  exact (boundary_sum hn' m w z).trans (he z)

theorem construct {d : ℕ} (hd : 3 ≤ d) (hn : 3 ≤ n) (hm : 0 < m)
    (h : 2*m < n) (hw : w ≠ 0)
    (he : ∀ z : ℂ, (∑ i ∈ Finset.range n, (Winding.edge z (point n w i m)
      (point n w i (m+1)) + Winding.edge z (point n w i (m+1)) (point n w (i+1) m))) =
      ∑ i ∈ Finset.range d, Winding.edge z (root d^i) (root d^(i+1))) :
    StripDissection d n := by
  have hn' : 0 < n := by omega
  have hv (j : Fin m) : height w (leg n w 0 j.val) ≠ 0 := by
    simpa only [pow_zero,one_mul] using (leg_pos hn h hw 0 j).ne'
  exact of_tiles (α := Fin n) (m := m) ⟨⟨0,hn'⟩⟩ (Fintype.card_fin n) (fun i => spin hn' i.val)
    (point n w 1) w hm hw hv (construct_tiling hd hn h hw he)

end Poly.HexStrip.Rotating
