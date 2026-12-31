module

public import TrianglePieces.Frame

@[expose] public section

/-! A triangulated dissection is an ordinary dissection together with a
tiling of its prototype by t triangles. There is no face-to-face condition. -/
noncomputable section
namespace Poly.Pieces
open Set Complex Hepta
open scoped Classical Real

variable {n k t : ℕ} {z : ℂ}

structure Diagram (n k t : ℕ) where
  D : Dissection n k
  T : Fin t → Tri
  tile : Tiling D.P (fun j => (T j).body)

namespace Diagram
variable (A : Diagram n k t)

def placed (i : Fin k) (j : Fin t) : Tri := (A.T j).move (A.D.f i)

theorem part_tile (i : Fin k) : Tiling (A.D.part i) (fun j => (A.placed i j).body) := by
  simp only [placed,Tri.move_body]
  exact A.tile.image _

theorem all_tile : Tiling (frame n 1)
    (fun ij : Fin k × Fin t => (A.placed ij.1 ij.2).body) :=
  A.D.tiling.bind A.part_tile

include A in
theorem positive (hn : 3 ≤ n) : 0 < k ∧ 0 < t := by
  have h : (0:ℂ) ∈ ⋃ ij : Fin k × Fin t, (A.placed ij.1 ij.2).body :=
    A.all_tile.cover.symm ▸ sec_origin_mem hn
  obtain ⟨⟨i,j⟩,_⟩ := mem_iUnion.mp h
  exact ⟨Nat.zero_lt_of_lt i.isLt,Nat.zero_lt_of_lt j.isLt⟩

def V : Finset ℂ := Finset.univ.biUnion fun j => (A.T j).pts
def U : Finset ℂ := verts n ∪ Finset.univ.biUnion fun i => A.V.image (A.D.f i)
def base (p : ℂ) : ℝ := ∑ j, (A.T j).mass p
def cost (i : Fin k) (p : ℂ) : ℝ := ∑ j, (A.placed i j).mass p
def full (p : ℂ) : ℝ := ∑ i, A.cost i p
def diff (p : ℂ) : ℝ := A.full p - demand n p

theorem subV (j : Fin t) : (A.T j).pts ⊆ A.V :=
  Finset.subset_biUnion_of_mem (fun j => (A.T j).pts) (Finset.mem_univ j)

theorem inP (hz : z ∈ A.V) : z ∈ A.D.P := by
  obtain ⟨j,_,hj⟩ := Finset.mem_biUnion.mp hz
  exact A.tile.sub j ((A.T j).mem hj)

theorem inU (i : Fin k) (hz : z ∈ A.V) : A.D.f i z ∈ A.U :=
  Finset.mem_union_right _ (Finset.mem_biUnion.mpr
    ⟨i,Finset.mem_univ _,Finset.mem_image_of_mem _ hz⟩)

theorem in_frame (i : Fin k) (hz : z ∈ A.V) : A.D.f i z ∈ frame n 1 :=
  A.D.sub i (mem_image_of_mem _ (A.inP hz))

theorem placed_sub (i : Fin k) (j : Fin t) : (A.placed i j).pts ⊆ A.U := by
  rw [placed,Tri.move_pts]
  exact Finset.image_subset_iff.mpr fun _ h => A.inU i (A.subV j h)

theorem base_nn (z : ℂ) : 0 ≤ A.base z := Finset.sum_nonneg fun _ _ => Tri.mass_nn _ _

theorem base_pos (hz : z ∈ A.V) : 0 < A.base z := by
  obtain ⟨j,_,hj⟩ := Finset.mem_biUnion.mp hz
  exact Finset.sum_pos' (fun _ _ => Tri.mass_nn _ _)
    ⟨j,Finset.mem_univ _,((A.T j).mass_bounds hj).1⟩

theorem cost_move (i : Fin k) (z : ℂ) : A.cost i (A.D.f i z) = A.base z := by
  simp only [cost,placed,Tri.move_mass,base]

theorem cost_nn (i : Fin k) (z : ℂ) : 0 ≤ A.cost i z :=
  Finset.sum_nonneg fun _ _ => Tri.mass_nn _ _

theorem cost_le (i : Fin k) (z : ℂ) : A.cost i z ≤ A.full z :=
  Finset.single_le_sum (fun j _ => A.cost_nn j z) (Finset.mem_univ i)

theorem base_le (i : Fin k) (z : ℂ) : A.base z ≤ A.full (A.D.f i z) :=
  (A.cost_move i z).symm.trans_le (A.cost_le i _)

theorem full_nn (z : ℂ) : 0 ≤ A.full z := Finset.sum_nonneg fun i _ => A.cost_nn i z

theorem base_sum : ∑ z ∈ A.V, A.base z = (t:ℝ)*π := by
  unfold base
  rw [Finset.sum_comm]
  simp only [fun j => (A.T j).mass_sum A.V (A.subV j),Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]

theorem full_sum : ∑ z ∈ A.U, A.full z = ((k*t:ℕ):ℝ)*π := by
  unfold full cost
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_comm (s := A.U),fun i j => (A.placed i j).mass_sum A.U (A.placed_sub i j)]
  simp [nsmul_eq_mul,mul_assoc]

theorem balance (hn : 3 ≤ n) (z : ℂ) : twice (A.full z) = twice (demand n z) := by
  have h := signal_triangles A.all_tile z
  rw [signal_frame hn,Fintype.sum_prod_type] at h
  exact h.symm

theorem diff_nn (hn : 3 ≤ n) (z : ℂ) : 0 ≤ A.diff z := by
  apply sub_nonneg.mpr
  by_contra! hl
  linarith [jump_ge (A.balance hn z).symm hl,A.full_nn z,demand_lt hn z]

theorem diff_sum (hn : 3 ≤ n) :
    ∑ z ∈ A.U, A.diff z = ((k*t:ℕ) - ((n:ℝ)-2))*π := by
  rw [show A.diff = fun p => A.full p - demand n p from rfl,Finset.sum_sub_distrib,
    A.full_sum,demand_sum hn (s := A.U) (Finset.subset_union_left)]
  ring

include A in
theorem lower (hn : 3 ≤ n) : n-2 ≤ k*t := by
  have h := Finset.sum_nonneg (s := A.U) (fun z _ => A.diff_nn hn z)
  rw [A.diff_sum hn] at h
  have he := sub_nonneg.mp (nonneg_of_mul_nonneg_left h Real.pi_pos)
  rw [← Nat.cast_ofNat (R := ℝ) (n := 2),← Nat.cast_sub (by omega : 2 ≤ n)] at he
  exact_mod_cast he

theorem off_le (hn : 3 ≤ n) (i : Fin k) (hz : z ∈ A.V) (ho : A.D.f i z ∉ verts n) :
    π ≤ A.diff (A.D.f i z) := by
  have h : 0 < A.full (A.D.f i z) := (A.base_pos hz).trans_le (A.base_le i _)
  have h' := A.balance hn (A.D.f i z)
  rw [diff,demand,ite_eq_right ho,sub_zero]
  rw [demand,ite_eq_right ho] at h'
  simpa using jump_ge h' h

theorem no_extra (hn : 3 ≤ n) (he : k*t = n-2) (i : Fin k) (hz : z ∈ A.V) :
    A.D.f i z ∈ verts n := by
  by_contra ho
  have h := (A.off_le hn i hz ho).trans (Finset.single_le_sum
    (fun p _ => A.diff_nn hn p) (A.inU i hz))
  rw [A.diff_sum hn,he,Nat.cast_sub (by omega : 2 ≤ n)] at h
  norm_num at h
  linarith [Real.pi_pos]

theorem one_extra (hn : 3 ≤ n) (he : k*t = n-1) {i j : Fin k} {x y : ℂ}
    (hx : x ∈ A.V) (hy : y ∈ A.V)
    (hi : A.D.f i x ∉ verts n) (hj : A.D.f j y ∉ verts n) :
    A.D.f i x = A.D.f j y := by
  by_contra hne
  have hs : ({A.D.f i x,A.D.f j y} : Finset ℂ) ⊆ A.U := by
    simp [Finset.insert_subset_iff,A.inU i hx,A.inU j hy]
  have h := Finset.sum_le_sum_of_subset_of_nonneg (f := A.diff) hs
    (fun p _ _ => A.diff_nn hn p)
  rw [Finset.sum_pair hne,A.diff_sum hn,he,Nat.cast_sub (by omega : 1 ≤ n)] at h
  push_cast at h
  linarith [A.off_le hn i hx hi,A.off_le hn j hy hj,Real.pi_pos]

theorem extra_cap (hn : 3 ≤ n) (he : k*t = n-1) (hz : z ∈ A.U) (ho : z ∉ verts n) :
    A.full z ≤ π := by
  have h := Finset.single_le_sum (fun p _ => A.diff_nn hn p) hz
  rw [A.diff_sum hn,he,Nat.cast_sub (by omega : 1 ≤ n),diff,demand,ite_eq_right ho] at h
  push_cast at h
  linarith

end Diagram
end Poly.Pieces
