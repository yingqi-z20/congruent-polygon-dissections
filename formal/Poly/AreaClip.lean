module

public import Poly.AreaTriangle

@[expose] public section

/-! Clipping a triangle by a single affine half-plane. If only one
vertex is strictly on the retained side, the clipped polygon is an
explicit triangle. The complementary case follows by subtraction. -/

noncomputable section
namespace Poly.Area
open Hepta Set Complex MeasureTheory Filter TriGrid

def mark (P : Set ℂ) (z : ℂ) : ℤ := bit (z ∈ P)

theorem mark_yes {P : Set ℂ} {z} (h : z ∈ P) : mark P z = 1 := bit_true h
theorem mark_no {P : Set ℂ} {z} (h : z ∉ P) : mark P z = 0 := bit_false h

inductive Span : (ℂ → ℤ) → Prop
  | zero : Span 0
  | triangle (a b c : ℂ) : Span (mark (tri a b c))
  | sub {f g} : Span f → Span g → Span (f-g)
  | congr {f g} : Span f → f =ᵐ[volume] g → Span g

theorem Span.add {f g} (hf : Span f) (hg : Span g) : Span (f+g) := by
  simpa using hf.sub (Span.zero.sub hg)

abbrev Wall := ℂ →ᵃ[ℝ] ℝ

def side (L : Wall) : Set ℂ := {z | 0 ≤ L z}

variable {L : Wall} {a b c z : ℂ}

theorem wall_ne_ae (ha : L a ≠ 0) : ∀ᵐ z ∂volume, L z ≠ 0 := by
  let S := AffineSubspace.comap L (AffineSubspace.mk' 0 (⊥ : Submodule ℝ ℝ))
  have h (z) : z ∈ S ↔ L z = 0 := by
    rw [AffineSubspace.mem_comap,AffineSubspace.mem_mk']
    simp
  have he : S ≠ ⊤ := by
    intro he
    exact ha ((h a).mp (he.symm ▸ AffineSubspace.mem_top ℝ ℂ a))
  rw [ae_iff]
  exact measure_mono_null (fun z hz => (h z).mpr (not_not.mp hz))
    (Measure.addHaar_affineSubspace volume S he)

theorem wall_combination (L : Wall) (a b c : ℂ) (r t : ℝ) :
    L (a + r • (b-a) + t • (c-a)) = L a + r*(L b-L a) + t*(L c-L a) := by
  have add (x y : ℂ) : L (x+y) = L x + L.linear y := by
    rw [add_comm]
    exact (L.map_vadd x y).trans (add_comm ..)
  have diff (x y : ℂ) : L.linear (x-y) = L x-L y := L.linear_apply_vsub x y
  rw [add,add,map_smul,map_smul,diff,diff,smul_eq_mul,smul_eq_mul]

def ratio (L : Wall) (a b : ℂ) := (L a-L b)/L a

private theorem ratio_one (ha : 0 < L a) (hb : L b ≤ 0) : 1 ≤ ratio L a b := by
  rw [ratio,le_div_iff₀ ha]
  linarith

def cross (L : Wall) (a b : ℂ) := a + (ratio L a b)⁻¹ • (b-a)

theorem clip_one (ha : 0 < L a) (hb : L b ≤ 0) (hc : L c ≤ 0) :
    tri a b c ∩ side L = tri a (cross L a b) (cross L a c) := by
  have hb1 := ratio_one ha hb
  have hc1 := ratio_one ha hc
  have hb' := (zero_lt_one.trans_le hb1).ne'
  have hc' := (zero_lt_one.trans_le hc1).ne'
  have he (r t : ℝ) : a + (r*ratio L a b) • (cross L a b - a) +
      (t*ratio L a c) • (cross L a c - a) = a + r • (b-a) + t • (c-a) := by
    rw [cross,cross,add_sub_cancel_left,add_sub_cancel_left,smul_smul,smul_smul,
      mul_inv_cancel_right₀ hb',mul_inv_cancel_right₀ hc']
  have hw (r t : ℝ) : 0 ≤ L (a+r • (b-a)+t • (c-a)) ↔
      r*ratio L a b + t*ratio L a c ≤ 1 := by
    rw [wall_combination,ratio,ratio,← mul_div_assoc,← mul_div_assoc,← add_div,
      div_le_iff₀ ha]
    constructor <;> intro h <;> linarith
  ext z
  rw [mem_inter_iff,tri_mem,tri_mem]
  constructor
  · rintro ⟨⟨r,t,hr,ht,_,rfl⟩,hz⟩
    exact ⟨_,_,mul_nonneg hr (zero_le_one.trans hb1),mul_nonneg ht (zero_le_one.trans hc1),
      (hw r t).mp hz,(he r t).symm⟩
  · rintro ⟨x,y,hx,hy,hxy,rfl⟩
    let r := x/ratio L a b
    let t := y/ratio L a c
    have hr : 0 ≤ r := div_nonneg hx (zero_le_one.trans hb1)
    have ht : 0 ≤ t := div_nonneg hy (zero_le_one.trans hc1)
    have hx' : r*ratio L a b = x := div_mul_cancel₀ _ hb'
    have hy' : t*ratio L a c = y := div_mul_cancel₀ _ hc'
    have h := he r t
    rw [hx',hy'] at h
    rw [h]
    refine ⟨⟨r,t,hr,ht,?_,rfl⟩,(hw r t).mpr (by rwa [hx',hy'])⟩
    exact (add_le_add (div_le_self hx hb1) (div_le_self hy hc1)).trans hxy

private theorem side_all (ha : 0 ≤ L a) (hb : 0 ≤ L b) (hc : 0 ≤ L c) :
    tri a b c ⊆ side L := by
  apply convexHull_min _ (Convex.affine_preimage L (convex_Ici 0))
  rintro z (rfl|rfl|rfl)
  · exact ha
  · exact hb
  · exact hc

private theorem clip_none (ha : L a ≤ 0) (hb : L b < 0) (hc : L c ≤ 0) :
    Span (mark (tri a b c ∩ side L)) := by
  apply Span.zero.congr
  filter_upwards [wall_ne_ae hb.ne] with z hz
  symm
  apply mark_no
  rintro ⟨h,h'⟩
  have hn : 0 ≤ -L z := side_all (L := -L) (neg_nonneg.mpr ha)
    (neg_nonneg.mpr hb.le) (neg_nonneg.mpr hc) h
  exact hz (le_antisymm (neg_nonneg.mp hn) h')

private theorem clip_positive (ha : 0 ≤ L a) (hb : L b < 0) (hc : L c < 0) :
    Span (mark (tri a b c ∩ side L)) := by
  rcases eq_or_lt_of_le ha with he | hp
  · exact clip_none he.symm.le hb hc.le
  rw [clip_one hp hb.le hc.le]
  exact .triangle ..

private theorem clip_negative (ha : L a < 0) (hb : 0 ≤ L b) (hc : 0 ≤ L c) :
    Span (mark (tri a b c ∩ side L)) := by
  have h : Span (mark (tri a b c ∩ side (-L))) := by
    rw [clip_one (L := -L) (neg_pos.mpr ha) (neg_nonpos.mpr hb) (neg_nonpos.mpr hc)]
    exact .triangle ..
  apply ((Span.triangle a b c).sub h).congr
  filter_upwards [wall_ne_ae ha.ne] with z hz
  rw [Pi.sub_apply]
  by_cases h : z ∈ tri a b c
  · rcases lt_or_gt_of_ne hz with h'|h'
    · rw [mark_yes h,mark_yes (show z ∈ tri a b c ∩ side (-L) from
        ⟨h,neg_nonneg.mpr h'.le⟩),mark_no (fun hz : z ∈ tri a b c ∩ side L => h'.not_ge hz.2),sub_self]
    · rw [mark_yes h,mark_no (show z ∉ tri a b c ∩ side (-L) from
        fun hz => h'.not_ge (neg_nonneg.mp hz.2)),
        mark_yes (show z ∈ tri a b c ∩ side L from ⟨h,h'.le⟩),sub_zero]
  · rw [mark_no h,mark_no (fun hz : z ∈ tri a b c ∩ side (-L) => h hz.1),
      mark_no (fun hz : z ∈ tri a b c ∩ side L => h hz.1),sub_zero]

theorem clip_triangle (L : Wall) (a b c : ℂ) : Span (mark (tri a b c ∩ side L)) := by
  have h₁ : tri a b c = tri b c a :=
    congrArg (convexHull ℝ) (by ext z; simp only [mem_insert_iff,mem_singleton_iff]; tauto)
  have h₂ : tri a b c = tri c a b :=
    congrArg (convexHull ℝ) (by ext z; simp only [mem_insert_iff,mem_singleton_iff]; tauto)
  rcases lt_or_ge (L a) 0 with ha|ha <;>
    rcases lt_or_ge (L b) 0 with hb|hb <;> rcases lt_or_ge (L c) 0 with hc|hc
  · exact clip_none ha.le hb hc.le
  · rw [h₂]; exact clip_positive hc ha hb
  · rw [h₁]; exact clip_positive hb hc ha
  · exact clip_negative ha hb hc
  · exact clip_positive ha hb hc
  · rw [h₁]; exact clip_negative hb hc ha
  · rw [h₂]; exact clip_negative hc ha hb
  · rw [inter_eq_self_of_subset_left (side_all ha hb hc)]
    exact .triangle ..

theorem mark_inter (P Q : Set ℂ) : mark (P ∩ Q) = mark P * mark Q := by
  funext z
  rw [Pi.mul_apply]
  by_cases h : z ∈ P
  · by_cases h' : z ∈ Q
    · rw [mark_yes (show z ∈ P ∩ Q from ⟨h,h'⟩),mark_yes h,mark_yes h',one_mul]
    · rw [mark_no (fun hz : z ∈ P ∩ Q => h' hz.2),mark_no h',mul_zero]
  · rw [mark_no (fun hz : z ∈ P ∩ Q => h hz.1),mark_no h,zero_mul]

theorem Span.side_mul {f : ℂ → ℤ} (h : Span f) (L : Wall) : Span (f * mark (side L)) := by
  induction h with
  | zero => rw [zero_mul]; exact .zero
  | triangle a b c => rw [← mark_inter]; exact clip_triangle _ _ _ _
  | sub _ _ h₁ h₂ => rw [sub_mul]; exact h₁.sub h₂
  | congr _ he ih => exact ih.congr (he.mul EventuallyEq.rfl)

end Poly.Area
