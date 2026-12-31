module

public import Poly.HexPlaneTriple
public import Poly.HexPlaneStrip

@[expose] public section

/-! The two sufficient constructions for swept strips in a regular hexagon.
The square-factor tiles have two legs. The rhombus subdivisions have one. -/

noncomputable section
namespace Poly
open Set Hepta

namespace HexStrip
variable (F : (ℝ × ℝ) ≃L[ℝ] ℂ) {b c d : ℝ}

theorem axis_ne (hb : 0 < b) : F (b,0) ≠ 0 := by
  rw [ne_eq,F.map_eq_zero_iff]
  exact fun he => hb.ne' (congrArg Prod.fst he)

theorem leg_nonparallel (hb : 0 < b) (hcd : c < d) :
    height (F (b,0)) (bend F (0,d) - bend F (0,c)) ≠ 0 := by
  intro he
  obtain ⟨r,hr⟩ := (height_eq (axis_ne F hb)).mp (he.trans (map_zero _).symm)
  rw [zero_add,bend_apply,bend_apply,← map_sub,← map_smul] at hr
  have e := congrArg Prod.snd (F.injective hr)
  simp only [Prod.snd_sub,Prod.smul_snd,smul_zero] at e
  exact (sub_pos.mpr hcd).ne' e

/-- A segment confined to one linear branch of the fold sweeps out
precisely a closed parallelogram, including both end segments. -/
theorem leg_eq (hb : 0 < b) (hcd : c < d)
    (r : ℝ) (hr : ∀ y ∈ Icc c d, min y 0 = r*y) :
    para (bend F (0,c)) (F (b,0)) (bend F (0,d) - bend F (0,c)) =
      bend F '' (Icc 0 b ×ˢ Icc c d) := by
  have hd := sub_pos.mpr hcd
  have eq (a t : ℝ) (h : c+t*(d-c) ∈ Icc c d) :
      bend F (0,c) + a • F (b,0) + t • (bend F (0,d) - bend F (0,c)) =
      bend F (a*b,c+t*(d-c)) := by
    simp only [bend_apply,hr c (left_mem_Icc.mpr hcd.le),hr d (right_mem_Icc.mpr hcd.le),
      hr _ h,← map_sub,← map_smul,← map_add]
    congr 1
    ext <;> simp; ring
  ext z
  constructor
  · rintro ⟨a,ha,t,ht,rfl⟩
    have h : c+t*(d-c) ∈ Icc c d :=
      ⟨le_add_of_nonneg_right (mul_nonneg ht.1 hd.le),
       by linarith [mul_le_mul_of_nonneg_right ht.2 hd.le]⟩
    refine ⟨_,⟨⟨mul_nonneg ha.1 hb.le,?_⟩,h⟩,(eq a t h).symm⟩
    exact (mul_le_mul_of_nonneg_right ha.2 hb.le).trans_eq (one_mul _)
  · rintro ⟨⟨x,y⟩,⟨hx,hy⟩,rfl⟩
    have he : c + (y-c)/(d-c)*(d-c) = y := by rw [div_mul_cancel₀ _ hd.ne',add_sub_cancel]
    refine ⟨x/b,⟨div_nonneg hx.1 hb.le,(div_le_one hb).mpr hx.2⟩,(y-c)/(d-c),
      ⟨div_nonneg (sub_nonneg.mpr hy.1) hd.le,(div_le_one hd).mpr (sub_le_sub hy.2 le_rfl)⟩,?_⟩
    rw [eq _ _ (he.symm ▸ hy),he,div_mul_cancel₀ _ hb.ne']

/-- The two-leg path runs from (1,-1) via the origin to (0,2) in axial coordinates. -/
def bandStrip (hb : 0 < b) : Strip (band F 0 b) := by
  let p : ℕ → ℂ := fun i => bend F (0,if i = 0 then -1 else if i = 1 then 0 else 2)
  let B : Fin 2 → Set ℂ := fun i => para (p i.val) (F (b,0)) (p (i.val+1) - p i.val)
  have lo : B 0 = bend F '' (Icc 0 b ×ˢ Icc (-1) 0) :=
    leg_eq F hb (by norm_num) 1 (fun y hy => (min_eq_left hy.2).trans (one_mul y).symm)
  have hi : B 1 = bend F '' (Icc 0 b ×ˢ Icc 0 2) :=
    leg_eq F hb (by norm_num) 0 (fun y hy => (min_eq_right hy.1).trans (zero_mul y).symm)
  refine ⟨2,by decide,p,F (b,0),axis_ne F hb,?_,show Tiling _ B from ⟨?_,?_⟩⟩
  · exact Fin.forall_fin_two.mpr ⟨leg_nonparallel F hb (c := -1) (d := 0) (by norm_num),
      leg_nonparallel F hb (c := 0) (d := 2) (by norm_num)⟩
  · have e : (⋃ i, B i) = B 0 ∪ B 1 := by ext; rw [mem_iUnion,Fin.exists_fin_two,mem_union]
    rw [e,lo,hi,← image_union,← prod_union,Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)]
    rfl
  · have h : Disjoint (interior (B 0)) (interior (B 1)) := by
      rw [lo,hi,← Homeomorph.image_interior,← Homeomorph.image_interior,
        disjoint_image_iff (bend F).injective,interior_prod_eq,interior_prod_eq,
        interior_Icc,interior_Icc,interior_Icc]
      exact disjoint_left.mpr fun _ hx hy => hx.2.2.not_ge hy.2.1.le
    intro i j hij
    fin_cases i <;> fin_cases j <;> norm_num at hij
    · exact h
    · exact h.symm

/-- The same parametrization restricted to the straight upper branch. -/
def straightStrip (hb : 0 < b) : Strip (F '' (Icc 0 b ×ˢ Icc 0 1)) := by
  let p : ℕ → ℂ := fun i => bend F (0,i)
  refine ⟨1,by decide,p,F (b,0),axis_ne F hb,?_,⟨?_,fun i j h => (h (Subsingleton.elim i j)).elim⟩⟩
  · rw [Fin.forall_fin_one]
    simpa [p] using leg_nonparallel F hb (c := 0) (d := 1) zero_lt_one
  · ext z
    rw [mem_iUnion,Fin.exists_fin_one]
    simp only [p,Fin.val_zero,Nat.cast_zero,zero_add,Nat.cast_one]
    rw [leg_eq F hb zero_lt_one 0 (fun y hy => (min_eq_right hy.1).trans (zero_mul y).symm)]
    have h : bend F '' (Icc 0 b ×ˢ Icc 0 1) = F '' (Icc 0 b ×ˢ Icc 0 1) := by
      apply image_congr
      intro y hy
      rw [bend_apply,min_eq_right hy.2.1,sub_zero]
    rw [h]

end HexStrip

open HexStrip HexPlane

theorem hexagon_strip_three (t : ℕ) (ht : 1 ≤ t) : StripDissection 6 (3*t) := by
  have ha : (0:ℝ) < 1/t := one_div_pos.mpr (by exact_mod_cast ht)
  obtain ⟨f,hf⟩ := rhombus_subdivision t ht
  let e := (Fintype.equivFinOfCardEq (show Fintype.card (Fin 3 × Fin t) = 3*t by simp)).symm
  have hc := HexPlane.para_cell ha zero_lt_one
  exact ⟨⟨_,fun i => f (e i),region_cell hc,hc.thick,(hf.reindex e).cover,(hf.reindex e).apart⟩,
    ⟨straightStrip E ha⟩⟩

theorem hexagon_strip_square (s t : ℕ) (hs : 2 ≤ s) (ht : 1 ≤ t) :
    StripDissection 6 (t*s^2) := by
  obtain ⟨D,hD,_⟩ := hexagon_square_factor_witness s t hs ht
  refine ⟨D,?_⟩
  rw [hD,piece_eq_band t hs]
  exact ⟨bandStrip (unitBasis hs) (width_pos s ht)⟩

/-- Positive direction of Theorem 1 in `hexagon/strips.zh.md`. -/
theorem hexagon_strip_sufficient {k : ℕ} (hk : 0 < k)
    (h : 3 ∣ k ∨ ∃ s : ℕ, 2 ≤ s ∧ s^2 ∣ k) : StripDissection 6 k := by
  rcases h with ⟨t,rfl⟩ | ⟨s,hs,t,rfl⟩
  · exact hexagon_strip_three t (Nat.pos_of_mul_pos_left hk)
  · rw [mul_comm]
    exact hexagon_strip_square s t hs (Nat.pos_of_mul_pos_left hk)

end Poly
