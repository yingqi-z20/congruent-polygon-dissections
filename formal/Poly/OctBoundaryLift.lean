module

public import Poly.HexStripLift

@[expose] public section

/-! Noncommutative form of HexStripLift. Products are taken along
successive radial samples in order. The only condition on a potential
inside a single patch is compatibility of its increments. -/

noncomputable section
namespace Poly.HexStrip.PathLift
open Set Metric Filter Topology
open Lift (owner own pivot patch lebesgue)
variable {ι : Type*} [Finite ι] (C : ι → Set ℂ)
  {G : Type} [Group G] [Nonempty ι] (L : ι → ℂ → G)

def value (z x : ℂ) : G := (L (owner C x) z)⁻¹ * L (owner C x) x

def inc (x y : ℂ) : G :=
  (value C L (pivot C x y) x)⁻¹ * value C L (pivot C x y) y

def Compatible : Prop :=
  ∀ i j, ∀ x ∈ C i, ∀ y ∈ C i, x ∈ C j → y ∈ C j →
    (L i x)⁻¹ * L i y = (L j x)⁻¹ * L j y

omit [Finite ι] in
private theorem value_eq (hl : Compatible C L) {x z : ℂ} {i : ι}
    (hx : x ∈ C i) (hz : x ∈ patch C z) :
    value C L z x = (L i z)⁻¹ * L i x := by
  have ho := own C (mem_iUnion.mpr ⟨i,hx⟩)
  exact hl _ _ _ (hz _ ho) _ ho (hz _ hx) hx

omit [Finite ι] in
private theorem inc_eq (hl : Compatible C L) {x y z : ℂ}
    (ux : x ∈ ⋃ i, C i) (uy : y ∈ ⋃ i, C i)
    (hx : x ∈ patch C z) (hy : y ∈ patch C z) :
    inc C L x y = (value C L z x)⁻¹ * value C L z y := by
  have hp : x ∈ patch C (pivot C x y) ∧ y ∈ patch C (pivot C x y) :=
    Classical.epsilon_spec (show ∃ t, x ∈ patch C t ∧ y ∈ patch C t from ⟨z,hx,hy⟩)
  have e (u : ℂ) (hu : u ∈ ⋃ i, C i) (hu' : u ∈ patch C z)
      (hv : u ∈ patch C (pivot C x y)) :
      value C L z u = ((L (owner C x) z)⁻¹ * L (owner C x) (pivot C x y)) *
          value C L (pivot C x y) u := by
    rw [hl (owner C x) (owner C u) z (hx _ (own C ux)) _ (hp.1 _ (own C ux))
      (hu' _ (own C hu)) (hv _ (own C hu))]
    unfold value
    group
  rw [e x ux hx hp.1,e y uy hy hp.2,inc]
  group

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


private def primitive (N j : ℕ) (x : ℂ) :=
  ((List.range j).map fun a => inc C L (radial N a x) (radial N (a+1) x)).prod

omit [Finite ι] in
private theorem small {N : ℕ} {δ : ℝ} (hN : 0 < N) (hδ : 1 / (N:ℝ) < δ/2)
    (hl : Compatible C L) (hc : Convex ℝ (⋃ i, C i)) (h0 : 0 ∈ ⋃ i, C i)
    (hb : ∀ x ∈ ⋃ i, C i, ‖x‖ ≤ 1)
    (hp : ∀ x ∈ ⋃ i, C i, ∃ z, ball x δ ⊆ patch C z)
    {x y : ℂ} (hx : x ∈ ⋃ i, C i) (hy : y ∈ ⋃ i, C i) (hxy : dist y x < δ/2) :
    (primitive C L N N x)⁻¹ * primitive C L N N y = inc C L x y := by
  have hd : 0 < δ := by linarith [dist_nonneg (x := y) (y := x)]
  let X := fun j => radial N j x
  let Y := fun j => radial N j y
  have hu {j} (hj : j ≤ N) : X j ∈ ⋃ i, C i := radial_mem hc h0 hN hj hx
  have hv {j} (hj : j ≤ N) : Y j ∈ ⋃ i, C i := radial_mem hc h0 hN hj hy
  have hstep (j : ℕ) (h₁ : j+1 ≤ N) :
      inc C L (X j) (Y j) * inc C L (Y j) (Y (j+1)) =
      inc C L (X j) (X (j+1)) * inc C L (X (j+1)) (Y (j+1)) := by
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
    group
  have iterate (j : ℕ) (hj : j ≤ N) :
      primitive C L N j y = primitive C L N j x * inc C L (X j) (Y j) := by
    induction j with
    | zero => simp [primitive,X,Y,radial,inc]
    | succ j ih =>
      have he (z) : primitive C L N (j+1) z =
          primitive C L N j z * inc C L (radial N j z) (radial N (j+1) z) :=
        List.prod_range_succ _ _
      rw [he,he,ih (by omega),mul_assoc,hstep j hj,mul_assoc]
  rw [iterate N le_rfl,inv_mul_cancel_left]
  simp only [X,Y,radial,div_self (show (N:ℝ) ≠ 0 by exact_mod_cast hN.ne'),one_smul]

omit [Nonempty ι] in
/-- Exactness of compatible increments on a finite closed connected cover.
Only the ambient domain is required to be convex. -/
theorem potential (hcompact : IsCompact (⋃ i, C i)) (hc : Convex ℝ (⋃ i, C i))
    (h0 : 0 ∈ ⋃ i, C i) (hb : ∀ x ∈ ⋃ i, C i, ‖x‖ ≤ 1)
    (hclosed : ∀ i, IsClosed (C i)) (hconn : ∀ i, IsPreconnected (C i))
    (hl : Compatible C L) :
    ∃ F : ℂ → G, ∀ i, ∀ x ∈ C i, ∀ y ∈ C i, (F x)⁻¹ * F y = (L i x)⁻¹ * L i y := by
  have : Nonempty ι := ⟨(mem_iUnion.mp h0).choose⟩
  obtain ⟨δ,hd,hp⟩ := lebesgue C hcompact hclosed
  obtain ⟨n,hn⟩ := exists_nat_one_div_lt (half_pos hd)
  let N := n+1
  have hN : 0 < N := Nat.succ_pos n
  have hδ : 1 / (N:ℝ) < δ/2 := by simpa [N] using hn
  let F := primitive C L N N
  refine ⟨F, ?_⟩
  intro i x hx y hy
  apply (hconn i).induction₂ (fun p q => (F p)⁻¹ * F q = (L i p)⁻¹ * L i q) _ _ _ hx hy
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
    change (primitive C L N N p)⁻¹ * primitive C L N N q = _
    rw [small C L hN hδ hl hc h0 hb hp hpu hqu hdq, inc_eq C L hl hpu hqu hv hw,
      value_eq C L hl hqi hw, value_eq C L hl hpi hv]
    group
  · intro p q r _ _ _ h₁ h₂
    have h := congrArg₂ (· * ·) h₁ h₂
    simpa only [mul_assoc,mul_inv_cancel_left] using h
  · intro p q _ _ h
    simpa using congrArg Inv.inv h

end Poly.HexStrip.PathLift
