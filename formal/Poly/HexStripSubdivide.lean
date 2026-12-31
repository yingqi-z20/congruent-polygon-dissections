module

public import Poly.HexStrip
public import Poly.HexStripFlux

@[expose] public section

/-! Uniform refinement of arbitrary swept strips. The translation cutting
each parallelogram is independent of the leg of the polygonal path. -/

noncomputable section
namespace Poly.HexStrip
open Set Hepta

variable {n k m t : ℕ}

/-- A tiling by rigidly placed rows of parallelograms gives a dissection
by strips. Disjoint interiors within the prototype follow from any one row. -/
theorem of_tiles {α : Type*} [Fintype α] (hk : Nonempty α) (hc : Fintype.card α = k)
    (f : α → Iso) (p : ℕ → ℂ) (u : ℂ) (hm : 0 < m) (hu : u ≠ 0)
    (hv : ∀ l : Fin m, height u (p (l.val+1) - p l.val) ≠ 0)
    (h : Tiling (frame n 1) (fun t : α × Fin m =>
      f t.1 '' para (p t.2.val) u (p (t.2.val+1) - p t.2.val))) : StripDissection n k := by
  let C (l : Fin m) := para (p l.val) u (p (l.val+1) - p l.val)
  let P := ⋃ l, C l
  have cell (l) : Cell (C l) := para_cell _ hu (hv l)
  have hs : Region P := region_iUnion (fun l => region_cell (cell l))
  let l₀ : Fin m := ⟨0,hm⟩
  have ht : (interior P).Nonempty := (cell l₀).thick.mono (interior_mono (subset_iUnion C l₀))
  have H : Tiling (frame n 1) (fun i => f i '' P) := by
    simp only [P,image_iUnion]
    exact Tiling.group (B := fun i l => f i '' C l) h
      (fun i l => ((region_cell (cell l)).image (f i)).closed)
  have inner : Tiling P C := by
    obtain ⟨i⟩ := hk
    refine ⟨rfl,?_⟩
    intro l r hne
    have h' := h.apart (show (i,l) ≠ (i,r) from fun he => hne (congrArg Prod.snd he))
    change Disjoint (interior (f i '' C l)) (interior (f i '' C r)) at h'
    rwa [← iso_int,← iso_int,disjoint_image_iff (f i).injective] at h'
  let e := (Fintype.equivFinOfCardEq hc).symm
  let D : Dissection n k := ⟨P,fun i => f (e i),hs,ht,(H.reindex e).cover,(H.reindex e).apart⟩
  have S : Strip P := ⟨m,hm,p,u,hu,hv,inner⟩
  exact ⟨D,⟨S⟩⟩

def translation (u : ℂ) (i : Fin t) : Iso :=
  IsometryEquiv.addLeft ((i.val / (t:ℝ)) • u)

private theorem translate_part (ht : 0 < t) {u v : ℂ} (hu : u ≠ 0)
    (hv : height u v ≠ 0) (p : ℂ) (i : Fin t) :
    translation u i '' para p ((1/(t:ℝ)) • u) v =
      paraMap p hu hv '' (Icc (i.val / (t:ℝ)) ((i.val+1:ℝ)/t) ×ˢ Icc 0 1) := by
  have ht' : (0:ℝ) < t := by exact_mod_cast ht
  have he (a b : ℝ) :
      translation u i (p + a • ((1/(t:ℝ)) • u) + b • v) =
        paraMap p hu hv (((i.val:ℝ)+a)/t,b) := by
    rw [translation,IsometryEquiv.addLeft_apply,paraMap_apply,smul_smul]
    simp only [add_div,add_smul,mul_one_div]
    abel
  ext z
  constructor
  · rintro ⟨_,⟨a,ha,b,hb,rfl⟩,rfl⟩
    refine ⟨(((i.val:ℝ)+a)/t,b),⟨⟨?_,?_⟩,hb⟩,(he a b).symm⟩
    · exact div_le_div_of_nonneg_right (le_add_of_nonneg_right ha.1) ht'.le
    · exact div_le_div_of_nonneg_right (add_le_add_right ha.2 _) ht'.le
  · rintro ⟨⟨x,b⟩,⟨⟨h₁,h₂⟩,hb⟩,rfl⟩
    change i.val / (t:ℝ) ≤ x at h₁
    change x ≤ (i.val+1:ℝ)/t at h₂
    refine ⟨_,⟨x*t-i.val,⟨sub_nonneg.mpr ((div_le_iff₀ ht').mp h₁),
      by linarith [(le_div_iff₀ ht').mp h₂]⟩,b,hb,rfl⟩,?_⟩
    rw [he,add_sub_cancel,mul_div_cancel_right₀ _ ht'.ne']

theorem split_para (ht : 0 < t) {u v : ℂ} (hu : u ≠ 0)
    (hv : height u v ≠ 0) (p : ℂ) :
    Tiling (para p u v) (fun i : Fin t => translation u i '' para p ((1/(t:ℝ)) • u) v) := by
  simp_rw [translate_part ht hu hv]
  constructor
  · rw [para_image p hu hv,← image_iUnion]
    congr 1
    ext z
    simp only [mem_iUnion,mem_prod,mem_Icc,exists_and_right,subinterval ht]
  · intro i j hij
    rw [← Homeomorph.image_interior,← Homeomorph.image_interior,
      disjoint_image_iff (paraMap p hu hv).injective]
    simp only [interior_prod_eq,interior_Icc]
    have bound {i j : Fin t} (h : i < j) : ((i.val:ℝ)+1)/t ≤ j.val/(t:ℝ) :=
      div_le_div_of_nonneg_right (by exact_mod_cast (show i.val+1 ≤ j.val from h))
        (Nat.cast_nonneg _)
    refine disjoint_left.mpr (fun z hi hj => ?_)
    rcases lt_or_gt_of_ne hij with h|h
    · exact (hi.1.2.trans_le (bound h)).not_ge hj.1.1.le
    · exact (hj.1.2.trans_le (bound h)).not_ge hi.1.1.le

/-- Subdividing the sweeping vector into t pieces gives a strip
dissection with t times as many congruent copies. -/
theorem StripDissection.mul (h : StripDissection n k) (ht : 0 < t) :
    StripDissection n (k*t) := by
  by_cases hk : k = 0
  · simpa only [hk,zero_mul] using h
  obtain ⟨D,⟨S⟩⟩ := h
  let a : ℝ := 1/t
  let w := a • S.w
  have ha : 0 < a := one_div_pos.mpr (by exact_mod_cast ht)
  have hu : w ≠ 0 := smul_ne_zero ha.ne' S.wn
  have hv (l : Fin S.m) : height w (S.p (l.val+1) - S.p l.val) ≠ 0 := by
    rw [show w = a • S.w from rfl,height_scale_axis]
    exact div_ne_zero (S.nonparallel l) ha.ne'
  let C (l : Fin S.m) := para (S.p l.val) w (S.p (l.val+1) - S.p l.val)
  let R (t' : Fin S.m × Fin t) := translation S.w t'.2 '' C t'.1
  have hr : Tiling D.P R :=
    S.tiling.bind (B := fun l (i : Fin t) => translation S.w i '' C l)
      (fun l => split_para ht S.wn (S.nonparallel l) _)
  have hf := D.tiling.bind (B := fun i t' => D.f i '' R t') (fun i => hr.image (D.f i))
  let e : ((Fin k × Fin t) × Fin S.m) ≃ Fin k × Fin S.m × Fin t :=
    ⟨fun x => (x.1.1,x.2,x.1.2),fun y => ((y.1,y.2.2),y.2.1),fun _ => rfl,fun _ => rfl⟩
  let f (z : Fin k × Fin t) := (translation S.w z.2).trans (D.f z.1)
  refine of_tiles ⟨(⟨0,Nat.pos_of_ne_zero hk⟩,⟨0,ht⟩)⟩ (by simp) f S.p w S.pos hu hv ?_
  have h' := hf.reindex e
  change Tiling _ (fun x : (Fin k × Fin t) × Fin S.m =>
    D.f x.1.1 '' (translation S.w x.1.2 '' C x.2)) at h'
  simp only [image_image] at h'
  exact h'

end Poly.HexStrip
