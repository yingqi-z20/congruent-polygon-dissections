module

public import Poly.HexGridRealize

@[expose] public section

/-! An obstruction at a sixty-degree corner. It works at every positive
strip width and is independent of all lattice considerations. -/

noncomputable section
namespace Poly.HexRigid
open Hepta Set HexPlane HexStrip
open scoped RealInnerProductSpace

/-- The angle at p is at most sixty degrees, allowing a zero ray. -/
def narrow (p q r : ℂ) : Prop :=
  dist q p * dist r p ≤ dist q p ^ 2 + dist r p ^ 2 - dist q r ^ 2

/-- All pairs of points of A make angles at most sixty degrees at p. -/
def NarrowAt (A : Set ℂ) (p : ℂ) : Prop := ∀ q ∈ A, ∀ r ∈ A, narrow p q r

theorem narrow_inner (p q r : ℂ) :
    narrow p q r ↔ ‖q-p‖ * ‖r-p‖ ≤ 2 * ⟪q-p,r-p⟫ := by
  have h := norm_sub_sq_real (q-p) (r-p)
  rw [sub_sub_sub_cancel_right] at h
  simp only [narrow,dist_eq_norm,h]
  constructor <;> intro ha <;> linarith

theorem narrow.symm {p q r : ℂ} (h : narrow p q r) : narrow p r q := by
  rwa [narrow,dist_comm r q,add_comm,mul_comm]

theorem narrow_convex (p r : ℂ) : Convex ℝ {q | narrow p q r} := by
  intro x hx y hy a b ha hb hab
  rw [mem_ofPred,narrow_inner] at hx hy ⊢
  have he : a • x + b • y - p = a • (x-p) + b • (y-p) := by
    rw [smul_sub,smul_sub,sub_add_sub_comm,← add_smul,hab,one_smul]
  rw [he,inner_add_left,real_inner_smul_left,real_inner_smul_left]
  refine (mul_le_mul_of_nonneg_right (norm_add_le _ _) (norm_nonneg _)).trans ?_
  rw [norm_smul_of_nonneg ha,norm_smul_of_nonneg hb]
  nlinarith only [mul_le_mul_of_nonneg_left hx ha,mul_le_mul_of_nonneg_left hy hb]

theorem NarrowAt.hull {A : Set ℂ} {p : ℂ} (h : NarrowAt A p) :
    NarrowAt (convexHull ℝ A) p := by
  have ext (r) (hr : r ∈ A) : convexHull ℝ A ⊆ {q | narrow p q r} :=
    convexHull_min (fun q hq => h q hq r hr) (narrow_convex p r)
  intro q hq r hr
  have le : convexHull ℝ A ⊆ {r | narrow p r q} :=
    convexHull_min (fun r hr => (show narrow p q r from ext r hr hq).symm) (narrow_convex p q)
  exact (show narrow p r q from le hr).symm

theorem equilateral_narrow {p q r : ℂ} (hq : dist q p = dist r p)
    (hr : dist q r = dist r p) : NarrowAt (convexHull ℝ {p,q,r}) p := by
  apply NarrowAt.hull
  intro x hx y hy
  simp only [mem_insert_iff,mem_singleton_iff] at hx hy
  rcases hx with hx | hx | hx <;> rcases hy with hy | hy | hy <;> subst x <;> subst y <;>
    simp [narrow,dist_comm p q,dist_comm p r,dist_comm r q,hq,hr] <;>
    nlinarith

private theorem band_sq (x y u v : ℝ) :
    dist (bend E (x,y)) (bend E (u,v)) ^ 2 =
      (x - min y 0 - (u - min v 0))^2 +
      (x - min y 0 - (u - min v 0))*(y-v) + (y-v)^2 := by
  rw [dist_eq_norm,bend_apply,bend_apply,← map_sub,E_norm_sq]
  simp only [Prod.fst_sub,Prod.snd_sub]
  ring

private theorem narrow_sq {p q r : ℂ} (h : narrow p q r) :
    0 ≤ dist q p ^ 2 + dist r p ^ 2 - dist q r ^ 2 ∧
    dist q p ^ 2 * dist r p ^ 2 ≤ (dist q p ^ 2 + dist r p ^ 2 - dist q r ^ 2)^2 := by
  have hn : 0 ≤ dist q p * dist r p := mul_nonneg dist_nonneg dist_nonneg
  exact ⟨hn.trans h,by rw [← mul_pow]; exact pow_le_pow_left₀ hn h 2⟩

/-- The only possible apexes on a bent band are the six vertices.
Testing one pair of other vertices at each candidate then gives a
strictly larger angle. -/
theorem band_wide {a b : ℝ} (hab : a < b) {p : ℂ} (hp : p ∈ band E a b) :
    ¬ NarrowAt (band E a b) p := by
  obtain ⟨⟨x,y⟩,⟨hx,hy⟩,rfl⟩ := hp
  change x ∈ Icc a b at hx
  change y ∈ Icc (-1:ℝ) 2 at hy
  intro h
  have test (u v w z : ℝ) (hu : u ∈ Icc a b) (hv : v ∈ Icc (-1:ℝ) 2)
      (hw : w ∈ Icc a b) (hz : z ∈ Icc (-1:ℝ) 2) :=
    narrow_sq (h _ ⟨(u,v),⟨hu,hv⟩,rfl⟩ _ ⟨(w,z),⟨hw,hz⟩,rfl⟩)
  simp only [band_sq] at test
  have ha : a ∈ Icc a b := left_mem_Icc.mpr hab.le
  have hb : b ∈ Icc a b := right_mem_Icc.mpr hab.le
  have hm : (-1:ℝ) ∈ Icc (-1:ℝ) 2 := by norm_num
  have h0 : (0:ℝ) ∈ Icc (-1:ℝ) 2 := by norm_num
  have h2 : (2:ℝ) ∈ Icc (-1:ℝ) 2 := by norm_num
  have hend : x = a ∨ x = b := by
    by_contra! hne
    have hn := (test a y b y ha hy hb hy).1
    linarith only [hn,mul_pos (sub_pos.mpr (lt_of_le_of_ne hx.1 hne.1.symm))
      (sub_pos.mpr (lt_of_le_of_ne hx.2 hne.2))]
  have hver : y = -1 ∨ y = 0 ∨ y = 2 := by
    by_contra! hne
    rcases lt_or_gt_of_ne hne.2.1 with hneg | hpos
    · have hn := (test x (-1) x 0 hx hm hx h0).1
      norm_num [min_eq_left hneg.le] at hn
      linarith only [hn,mul_pos (sub_pos.mpr (lt_of_le_of_ne hy.1 hne.1.symm)) (neg_pos.mpr hneg)]
    · have hn := (test x 0 x 2 hx h0 hx h2).1
      norm_num [min_eq_right hpos.le] at hn
      linarith only [hn,mul_pos hpos (sub_pos.mpr (lt_of_le_of_ne hy.2 hne.2.2))]
  rcases hend with hxa | hxb <;> rcases hver with hy₁ | hy₀ | hy₂ <;> subst x <;> subst y
  · have hn := (test b (-1) a 0 hb hm ha h0).1
    norm_num at hn
    linarith
  · have hn := (test a (-1) a 2 ha hm ha h2).1
    norm_num at hn
  · have hn := (test b 2 a 0 hb h2 ha h0).1
    norm_num at hn
    linarith
  · have hn := (test a (-1) b 2 ha hm hb h2).1
    norm_num at hn
    linarith
  · have hn := (test a 0 b 2 ha h0 hb h2).1
    norm_num at hn
    linarith
  · have hn := (test a 2 b (-1) ha h2 hb hm).2
    norm_num at hn
    linarith only [hn,sq_pos_of_pos (sub_pos.mpr hab)]

/-- No union of moved positive-width bands can have a sixty-degree
corner. This also allows varying widths and overlapping copies. -/
theorem no_band_cover {ι : Type*} {a b : ι → ℝ} (hab : ∀ i, a i < b i)
    (f : ι → Iso) {T : Set ℂ} {p : ℂ} (hp : p ∈ T) (hn : NarrowAt T p) :
    (⋃ i, f i '' band E (a i) (b i)) ≠ T := by
  intro he
  obtain ⟨i,q,hq,rfl⟩ := mem_iUnion.mp (he.symm ▸ hp)
  have hs : f i '' band E (a i) (b i) ⊆ T :=
    he ▸ subset_iUnion (fun j => f j '' band E (a j) (b j)) i
  apply band_wide (hab i) hq
  intro x hx y hy
  have hv := hn _ (hs ⟨x,hx,rfl⟩) _ (hs ⟨y,hy,rfl⟩)
  simpa only [narrow,IsometryEquiv.dist_eq] using hv

theorem no_band_triangle {ι : Type*} {a b : ι → ℝ} (hab : ∀ i, a i < b i)
    (f : ι → Iso) {p q r : ℂ} (hq : dist q p = dist r p) (hr : dist q r = dist r p) :
    ¬ Tiling (convexHull ℝ {p,q,r}) (fun i => f i '' band E (a i) (b i)) := by
  intro h
  exact no_band_cover hab f (subset_convexHull ℝ _ (mem_insert ..))
    (equilateral_narrow hq hr) h.cover

/-- The uncut fixed prototype cannot tile any equilateral triangle. -/
theorem no_triangle {ι : Type*} (f : ι → Iso) {p q r : ℂ}
    (hq : dist q p = dist r p) (hr : dist q r = dist r p) :
    ¬ Tiling (convexHull ℝ {p,q,r}) (fun i => f i '' P E) := by
  rw [P_eq_band]
  exact no_band_triangle (a := fun _ => 0) (b := fun _ => 1)
    (fun _ => zero_lt_one) f hq hr

end Poly.HexRigid
