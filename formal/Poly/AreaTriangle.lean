module

public import Poly.AreaPara
public import Poly.TriGridBasic

@[expose] public section

/-! A triangle and its half-turn tile a parallelogram. Both the
endpoint valuation and the ordinary area are invariant under this
half-turn, so the parallelogram formula applies to triangles. -/

noncomputable section
namespace Poly.Area
open Hepta Complex MeasureTheory Set HexStrip Diam Boards TriGrid

variable {a b c u v d z : ℂ}

theorem tri_mem : z ∈ tri a b c ↔
    ∃ r t : ℝ, 0 ≤ r ∧ 0 ≤ t ∧ r+t ≤ 1 ∧ z = a + r • (b-a) + t • (c-a) := by
  have he : tri a b c = (IsometryEquiv.addLeft a) '' (stepMap a b c '' base) := by
    rw [base,sec_ref_triangle,LinearMap.image_convexHull,iso_hull]
    rw [image_image,image_insert_eq,image_insert_eq,image_singleton]
    simp [tri,stepMap]
  rw [he,image_image]
  constructor
  · rintro ⟨⟨r,t⟩,⟨hr,ht,h⟩,rfl⟩
    exact ⟨r,t,hr,ht,h,(add_assoc ..).symm⟩
  · rintro ⟨r,t,hr,ht,h,rfl⟩
    exact ⟨(r,t),⟨hr,ht,h⟩,(add_assoc ..).symm⟩

theorem tri_nonparallel (ht : (interior (tri a b c)).Nonempty) :
    b-a ≠ 0 ∧ height (b-a) (c-a) ≠ 0 := by
  obtain ⟨e,ha,hb,hc⟩ := coordinates ht
  have hu : b-a ≠ 0 := by
    apply sub_ne_zero.mpr
    intro h
    have he := e.injective (hb.trans (h.trans ha.symm))
    simp at he
  refine ⟨hu,?_⟩
  intro h
  obtain ⟨r,hr⟩ := (height_eq hu (x := 0) (y := c-a)).mp (by rw [h,map_zero])
  rw [zero_add] at hr
  have hb' : e.linear (1,0) = b-a := by
    have h : e ((1,0)+0) = e.linear (1,0)+e 0 := e.map_vadd 0 (1,0)
    rw [add_zero,hb,ha] at h
    exact (eq_sub_iff_add_eq.mpr h.symm)
  have he : e (r • (1,0)+0) = e.linear (r • (1,0))+e 0 := e.map_vadd 0 _
  rw [map_smul,hb',← hr,ha,sub_add_cancel] at he
  have h' := e.injective (he.trans hc.symm)
  simp at h'

private def invert (p : XY) := (1-p.1,1-p.2)

private def half (e : Bool) : Set XY := if e then invert '' base else base

private theorem split_square :
    (⋃ e, half e) = Icc (0:ℝ) 1 ×ˢ Icc 0 1 ∧
    Pairwise fun i j => Disjoint (interior (half i)) (interior (half j)) := by
  have hu : half true = {p | p.1 ≤ 1 ∧ p.2 ≤ 1 ∧ 1 ≤ p.1+p.2} := by
    ext ⟨x,y⟩
    constructor
    · rintro ⟨⟨a,b⟩,⟨ha,hb,hs⟩,h⟩
      simp only [invert,Prod.mk.injEq] at h
      dsimp at ha hb hs
      simp only [mem_ofPred_eq]
      exact ⟨by linarith,by linarith,by linarith⟩
    · rintro ⟨hx,hy,hs⟩
      dsimp at hx hy hs
      exact ⟨(1-x,1-y),⟨by dsimp; linarith,by dsimp; linarith,by dsimp; linarith⟩,
        by simp [invert]⟩
  have hl : half false = base := rfl
  constructor
  · ext ⟨x,y⟩
    simp only [mem_iUnion,Bool.exists_bool,hu,hl,base,mem_ofPred_eq,mem_prod,mem_Icc]
    constructor
    · rintro (⟨ha,hb,hs⟩ | ⟨ha,hb,hs⟩) <;> exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩
    · rintro ⟨⟨hx,hx'⟩,⟨hy,hy'⟩⟩
      rcases le_total (x+y) 1 with h|h
      · exact .inl ⟨hx,hy,h⟩
      · exact .inr ⟨hx',hy',h⟩
  · have h : Disjoint (interior (half false)) (interior (half true)) := by
      rw [hl,base,sec_ref_interior,hu]
      exact Set.disjoint_left.mpr fun _ hx hy => hx.2.2.not_ge (interior_subset hy).2.2
    rintro (_|_) (_|_) hn
    · exact (hn rfl).elim
    · exact h
    · exact h.symm
    · exact (hn rfl).elim

private def pieces (u v : ℂ) (e : Bool) : Set ℂ :=
  if e then shift (u+v) (opposite (tri 0 u v)) else tri 0 u v

private theorem split_para (hu : u ≠ 0) (hv : height u v ≠ 0) :
    Tiling (para 0 u v) (pieces u v) := by
  let F := paraMap 0 hu hv
  have he : tri 0 u v = F '' base := by
    ext z
    rw [tri_mem]
    constructor
    · rintro ⟨r,t,hr,ht,h,rfl⟩
      exact ⟨(r,t),⟨hr,ht,h⟩,by simp [F,paraMap_apply]⟩
    · rintro ⟨⟨r,t⟩,⟨hr,ht,h⟩,rfl⟩
      exact ⟨r,t,hr,ht,h,by simp [F,paraMap_apply]⟩
  have hf : pieces u v = fun e => F '' half e := by
    funext e
    cases e
    · exact he
    · simp only [pieces,half,↓reduceIte,opposite,shift,he,image_image]
      apply congrArg (fun f : XY → ℂ => f '' base)
      funext x
      simp only [F,paraMap_apply,invert,sub_smul,one_smul]
      abel
  rw [hf,para_image _ hu hv]
  refine ⟨?_,?_⟩
  · rw [← image_iUnion,split_square.1]
  · intro i j hij
    rw [← F.image_interior,← F.image_interior,disjoint_image_iff F.injective]
    exact split_square.2 hij

private theorem origin_triangle (hd : d ≠ 0) (ht : (interior (tri 0 u v)).Nonempty) :
    totalArea d (tri 0 u v) = 8*I*(volume.real (tri 0 u v):ℂ) := by
  have hu : u ≠ 0 := by simpa using (tri_nonparallel ht).1
  have hv : height u v ≠ 0 := by simpa using (tri_nonparallel ht).2
  have hp := cell_region (triangle_cell ht)
  have hp' (e) : Region (pieces u v e) := by
    cases e
    · exact hp
    · exact shift_region (region_opp hp) _
  have hS := split_para hu hv
  have hA (e) : totalArea d (pieces u v e) = totalArea d (tri 0 u v) := by
    cases e
    · rfl
    · rw [pieces,ite_eq_left rfl,totalArea_shift hd (region_opp hp),totalArea_opp]
  have hV (e) : volume.real (pieces u v e) = volume.real (tri 0 u v) := by
    cases e
    · rfl
    · exact (area_image_iso (IsometryEquiv.addLeft (u+v)) (region_opp hp).closed).trans
        (area_image_iso (IsometryEquiv.neg ℂ) hp.closed)
  have hA' := (totalArea_stable hd).add (hS.reindex finTwoEquiv) (fun _ => hp' _)
  have hV' := hS.area_sum hp'
  simp only [hA,Fin.sum_univ_two,para_area hd hu hv] at hA'
  simp only [hV,Fintype.sum_bool] at hV'
  rw [hV',ofReal_add] at hA'
  linear_combination hA' / 2

theorem tri_shift (a b c : ℂ) :
    shift a (tri 0 (b-a) (c-a)) = tri a b c := by
  change (IsometryEquiv.addLeft a) '' convexHull ℝ _ = _
  rw [iso_hull]
  simp [image_insert_eq,tri]

theorem triangle_area (hd : d ≠ 0) (ht : (interior (tri a b c)).Nonempty) :
    totalArea d (tri a b c) = 8*I*(volume.real (tri a b c):ℂ) := by
  rw [← tri_shift a b c] at ht ⊢
  change (interior ((IsometryEquiv.addLeft a) '' tri 0 (b-a) (c-a))).Nonempty at ht
  rw [← iso_int] at ht
  obtain ⟨_,x,hx,_⟩ := ht
  have h : (interior (tri 0 (b-a) (c-a))).Nonempty := ⟨x,hx⟩
  have hp := cell_region (triangle_cell h)
  rw [totalArea_shift hd hp,origin_triangle hd h]
  exact congrArg (fun t : ℝ => 8*I*(t:ℂ))
    (area_image_iso (IsometryEquiv.addLeft a) hp.closed).symm

end Poly.Area
