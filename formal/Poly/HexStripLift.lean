module

public import Poly.Basic

@[expose] public section

/-!
# Gluing potentials on a finite closed cover

The discrete lifting argument in `hexagon/strips.zh.md` also works without
subdividing edge intersections. Each patch consists of all points whose
incident cells contain a common pivot. A local potential on such a patch
is obtained by subtracting its value at the pivot.

On a compact convex domain, summing small increments along equally spaced
radii gives a global potential. When two endpoints are close, successive
pairs of radial samples lie in a common patch, so the difference telescopes.
Connectedness of each cell extends this identity to its full extent.
-/

noncomputable section
namespace Poly.HexStrip
open Set Metric Filter Topology

namespace Lift
variable {ι : Type*} [Finite ι] (C : ι → Set ℂ)

/-- The points in a patch are in no cell missing the pivot z. -/
def patch (z : ℂ) : Set ℂ := {x | ∀ i, x ∈ C i → z ∈ C i}

theorem patch_open (hc : ∀ i, IsClosed (C i)) (z : ℂ) : IsOpen (patch C z) := by
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  apply eventually_all.mpr
  intro i
  by_cases h : x ∈ C i
  · exact Eventually.of_forall fun _ _ => hx i h
  · exact ((hc i).isOpen_compl.eventually_mem h).mono fun _ hy he => (hy he).elim

theorem lebesgue {S : Set ℂ} (hs : IsCompact S) (hc : ∀ i, IsClosed (C i)) :
    ∃ δ > 0, ∀ x ∈ S, ∃ z, ball x δ ⊆ patch C z := by
  apply lebesgue_number_lemma_of_metric hs (patch_open C hc)
  exact fun x _ => mem_iUnion.mpr ⟨x,fun _ h => h⟩

variable [Nonempty ι] (L : ι → ℂ → ℝ)

def owner (x : ℂ) : ι := Classical.epsilon fun i => x ∈ C i

def value (z x : ℂ) : ℝ := L (owner C x) x - L (owner C x) z

def pivot (x y : ℂ) : ℂ := Classical.epsilon fun z => x ∈ patch C z ∧ y ∈ patch C z

def inc (x y : ℂ) : ℝ := value C L (pivot C x y) y - value C L (pivot C x y) x

def Compatible : Prop :=
  ∀ i j, ∀ x ∈ C i, ∀ y ∈ C i, x ∈ C j → y ∈ C j →
    L i y - L i x = L j y - L j x

omit [Finite ι] in
theorem own {x : ℂ} (hx : x ∈ ⋃ i, C i) : x ∈ C (owner C x) :=
  Classical.epsilon_spec (mem_iUnion.mp hx)

omit [Finite ι] in
theorem value_eq (hl : Compatible C L) {x z : ℂ} {i : ι}
    (hx : x ∈ C i) (hz : x ∈ patch C z) :
    value C L z x = L i x - L i z := by
  have ho := own C (mem_iUnion.mpr ⟨i,hx⟩)
  exact hl _ _ _ (hz _ ho) _ ho (hz _ hx) hx

omit [Finite ι] in
theorem inc_eq (hl : Compatible C L) {x y z : ℂ}
    (ux : x ∈ ⋃ i, C i) (uy : y ∈ ⋃ i, C i)
    (hx : x ∈ patch C z) (hy : y ∈ patch C z) :
    inc C L x y = value C L z y - value C L z x := by
  have hp : x ∈ patch C (pivot C x y) ∧ y ∈ patch C (pivot C x y) :=
    Classical.epsilon_spec (show ∃ t, x ∈ patch C t ∧ y ∈ patch C t from ⟨z,hx,hy⟩)
  have h := hl (owner C x) (owner C y) z (hx _ (own C ux)) _ (hp.1 _ (own C ux))
    (hy _ (own C uy)) (hp.2 _ (own C uy))
  unfold inc value
  linarith

private def radial (N j : ℕ) (x : ℂ) := ((j:ℝ) / N) • x

private theorem fraction {N j : ℕ} (hN : 0 < N) (hj : j ≤ N) :
    (j:ℝ) / N ∈ Icc (0:ℝ) 1 :=
  ⟨by positivity, (div_le_one (by exact_mod_cast hN)).mpr (by exact_mod_cast hj)⟩

private theorem radial_mem {S : Set ℂ} (hc : Convex ℝ S) (h0 : 0 ∈ S)
    {N j : ℕ} (hN : 0 < N) (hj : j ≤ N) {x : ℂ} (hx : x ∈ S) :
    radial N j x ∈ S := hc.smul_mem_of_zero_mem h0 hx (fraction hN hj)

private theorem radial_step {N : ℕ} (j : ℕ) {x : ℂ} (hx : ‖x‖ ≤ 1) :
    dist (radial N (j+1) x) (radial N j x) ≤ 1 / (N:ℝ) := by
  rw [radial, radial, dist_eq_norm, ← sub_smul, ← sub_div, Nat.cast_add, Nat.cast_one,
    add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by positivity)]
  exact mul_le_of_le_one_right (by positivity) hx

private theorem radial_dist {N j : ℕ} (hN : 0 < N) (hj : j ≤ N) (x y : ℂ) :
    dist (radial N j x) (radial N j y) ≤ dist x y := by
  rw [radial, radial, dist_smul₀, Real.norm_of_nonneg (fraction hN hj).1]
  exact mul_le_of_le_one_left dist_nonneg (fraction hN hj).2

private def primitive (N : ℕ) (x : ℂ) :=
  ∑ j ∈ Finset.range N, inc C L (radial N j x) (radial N (j+1) x)

omit [Finite ι] in
private theorem small {N : ℕ} {δ : ℝ} (hN : 0 < N) (hδ : 1 / (N:ℝ) < δ/2)
    (hl : Compatible C L) (hc : Convex ℝ (⋃ i, C i)) (h0 : 0 ∈ ⋃ i, C i)
    (hb : ∀ x ∈ ⋃ i, C i, ‖x‖ ≤ 1)
    (hp : ∀ x ∈ ⋃ i, C i, ∃ z, ball x δ ⊆ patch C z)
    {x y : ℂ} (hx : x ∈ ⋃ i, C i) (hy : y ∈ ⋃ i, C i) (hxy : dist y x < δ/2) :
    primitive C L N y - primitive C L N x = inc C L x y := by
  have hd : 0 < δ := by linarith [dist_nonneg (x := y) (y := x)]
  let X := fun j => radial N j x
  let Y := fun j => radial N j y
  have hu {j} (hj : j ≤ N) : X j ∈ ⋃ i, C i := radial_mem hc h0 hN hj hx
  have hv {j} (hj : j ≤ N) : Y j ∈ ⋃ i, C i := radial_mem hc h0 hN hj hy
  have hstep (j : ℕ) (hj : j ∈ Finset.range N) :
      inc C L (Y j) (Y (j+1)) - inc C L (X j) (X (j+1)) =
      inc C L (X (j+1)) (Y (j+1)) - inc C L (X j) (Y j) := by
    have h₁ : j+1 ≤ N := Finset.mem_range.mp hj
    have h₂ : j ≤ N := by omega
    obtain ⟨z,hz⟩ := hp (X j) (hu h₂)
    have hxl : X j ∈ patch C z := hz (mem_ball_self hd)
    have hxr : X (j+1) ∈ patch C z := hz (mem_ball.mpr
      ((radial_step j (hb x hx)).trans_lt (by linarith)))
    have hyj : dist (Y j) (X j) < δ/2 := (radial_dist hN h₂ y x).trans_lt hxy
    have hyl : Y j ∈ patch C z := hz (mem_ball.mpr (by linarith))
    have hyr : Y (j+1) ∈ patch C z := by
      apply hz
      apply mem_ball.mpr
      have hyy : dist (Y (j+1)) (Y j) < δ/2 := (radial_step j (hb y hy)).trans_lt hδ
      linarith [dist_triangle (Y (j+1)) (Y j) (X j)]
    rw [inc_eq C L hl (hv h₂) (hv h₁) hyl hyr, inc_eq C L hl (hu h₂) (hu h₁) hxl hxr,
      inc_eq C L hl (hu h₁) (hv h₁) hxr hyr, inc_eq C L hl (hu h₂) (hv h₂) hxl hyl]
    abel
  rw [primitive, primitive, ← Finset.sum_sub_distrib, Finset.sum_congr rfl hstep,
    Finset.sum_range_sub (fun i => inc C L (X i) (Y i))]
  have hinc : inc C L 0 0 = 0 := by simp [inc]
  simp only [X,Y,radial,Nat.cast_zero,zero_div,zero_smul,one_smul,sub_zero,div_self (show (N:ℝ) ≠ 0 by exact_mod_cast hN.ne'),hinc]

omit [Nonempty ι] in
/-- Exactness of compatible increments on a finite closed connected cover.
Only the ambient domain is required to be convex. -/
theorem potential (hcompact : IsCompact (⋃ i, C i)) (hc : Convex ℝ (⋃ i, C i))
    (h0 : 0 ∈ ⋃ i, C i) (hb : ∀ x ∈ ⋃ i, C i, ‖x‖ ≤ 1)
    (hclosed : ∀ i, IsClosed (C i)) (hconn : ∀ i, IsPreconnected (C i))
    (hl : Compatible C L) :
    ∃ F : ℂ → ℝ, ∀ i, ∀ x ∈ C i, ∀ y ∈ C i, F y - F x = L i y - L i x := by
  have : Nonempty ι := ⟨(mem_iUnion.mp h0).choose⟩
  obtain ⟨δ,hd,hp⟩ := lebesgue C hcompact hclosed
  obtain ⟨n,hn⟩ := exists_nat_one_div_lt (half_pos hd)
  let N := n+1
  have hN : 0 < N := Nat.succ_pos n
  have hδ : 1 / (N:ℝ) < δ/2 := by simpa [N] using hn
  let F := primitive C L N
  refine ⟨F, ?_⟩
  intro i x hx y hy
  apply (hconn i).induction₂ (fun p q => F q - F p = L i q - L i p) _ _ _ hx hy
  · intro p hpi
    have hpu : p ∈ ⋃ i, C i := mem_iUnion.mpr ⟨i,hpi⟩
    obtain ⟨z,hz⟩ := hp p hpu
    apply Metric.mem_nhdsWithin_iff.mpr
    refine ⟨δ/2,half_pos hd,?_⟩
    rintro q ⟨hq,hqi⟩
    have hqu : q ∈ ⋃ i, C i := mem_iUnion.mpr ⟨i,hqi⟩
    have hdq := mem_ball.mp hq
    have hw := hz (mem_ball.mpr (show dist q p < δ by linarith))
    have hv := hz (mem_ball_self hd)
    change primitive C L N q - primitive C L N p = _
    rw [small C L hN hδ hl hc h0 hb hp hpu hqu hdq, inc_eq C L hl hpu hqu hv hw,
      value_eq C L hl hqi hw, value_eq C L hl hpi hv]
    abel
  · intro p q r _ _ _ h₁ h₂
    linarith
  · intro p q _ _ h
    linarith

end Lift
end Poly.HexStrip
