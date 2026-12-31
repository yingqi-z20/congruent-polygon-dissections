module

public import Poly.HexPlaneFour

@[expose] public section

/-! Exact boundary of the alternative side-four prototype, including the
reflex corner at (1,0). -/

noncomputable section
namespace Poly.HexPlane
open Set Hepta

private def notch : Set ℂ := Y ⁻¹' Iic 0 ∩ Z ⁻¹' Iic (-1)

private theorem Q_bounds : Q =
    (X ⁻¹' Ici 0 ∩ (Y ⁻¹' Ici (-1) ∩ Z ⁻¹' Icc (-2) 0)) ∩ (interior notch)ᶜ := by
  ext z
  simp only [Q,notch,interior_inter,Y.interior_preimage Y_surj,Z.interior_preimage Z_surj,
    interior_Iic,mem_union,mem_inter_iff,mem_preimage,mem_compl_iff,mem_Ici,mem_Icc,mem_Iio,Z_eq]
  constructor
  · rintro (h|h) <;>
      exact ⟨⟨h.1,by linarith,by linarith,by linarith⟩,fun hh => by linarith⟩
  · rintro ⟨⟨hx,hy,hz⟩,hn⟩
    rcases lt_or_ge (Y z) 0 with h|h
    · exact .inl ⟨hx,hy,le_of_not_gt (fun h' => hn ⟨h,h'⟩),hz.2⟩
    · exact .inr ⟨hx,h,hz.1⟩

private theorem notch_closure : closure (interior notch) = notch := by
  have hc : Convex ℝ notch := ((convex_Iic _).linear_preimage Y.toLinearMap).inter
    ((convex_Iic _).linear_preimage Z.toLinearMap)
  have hn : (interior notch).Nonempty := by
    refine ⟨E (3,-1),?_⟩
    norm_num [notch,interior_inter,Y.interior_preimage Y_surj,Z.interior_preimage Z_surj,interior_Iic]
  have h : IsClosed notch :=
    (isClosed_Iic.preimage Y.continuous).inter (isClosed_Iic.preimage Z.continuous)
  exact (hc.closure_interior_eq_closure_of_nonempty_interior hn).trans h.closure_eq

theorem Q_interior (x y : ℝ) : E (x,y) ∈ interior Q ↔
    0 < x ∧ -1 < y ∧ 0 < x+y ∧ x+y < 2 ∧ (0 < y ∨ x+y < 1) := by
  rw [Q_bounds,interior_inter,interior_compl,notch_closure]
  simp only [notch,interior_inter,X.interior_preimage X_surj,Y.interior_preimage Y_surj,
    Z.interior_preimage Z_surj,interior_Ici,interior_Icc,mem_inter_iff,mem_preimage,
    mem_compl_iff,mem_Ioi,mem_Ioo,mem_Iic,X_E,Y_E,Z_E]
  constructor
  · rintro ⟨⟨hx,hy,hz⟩,hn⟩
    exact ⟨hx,hy,by linarith,by linarith,or_iff_not_imp_left.mpr fun h =>
      by linarith [lt_of_not_ge (fun h' => hn ⟨le_of_not_gt h,h'⟩)]⟩
  · rintro ⟨hx,hy,hz,hz',h⟩
    exact ⟨⟨hx,hy,by linarith,by linarith⟩,fun hn => by rcases h with h|h <;> linarith⟩

private theorem seg_mem (x y a b c d : ℝ) :
    E (x,y) ∈ segment ℝ (E (a,b)) (E (c,d)) ↔
      ∃ t ∈ Icc (0:ℝ) 1, x = a + t*(c-a) ∧ y = b + t*(d-b) := by
  rw [segment_eq_image',mem_image]
  simp only [← map_sub,← map_smul E,← map_add,E.injective.eq_iff,Prod.ext_iff,
    Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,Prod.fst_sub,Prod.snd_sub,smul_eq_mul]
  simp only [eq_comm]

theorem Q_frontier :
    frontier Q =
      segment ℝ (E (0,0)) (E (1,-1)) ∪
      segment ℝ (E (1,-1)) (E (2,-1)) ∪
      segment ℝ (E (2,-1)) (E (1,0)) ∪
      segment ℝ (E (1,0)) (E (2,0)) ∪
      segment ℝ (E (2,0)) (E (0,2)) ∪
      segment ℝ (E (0,2)) (E (0,0)) := by
  ext z
  obtain ⟨⟨x,y⟩,rfl⟩ := E.surjective z
  rw [frontier,Q_region.closed.closure_eq,mem_sdiff,Q_mem,Q_interior]
  simp only [mem_union,seg_mem]
  constructor
  · rintro ⟨h|h,hn⟩
    · rcases h.2.2.1.eq_or_lt with h₁ | h₁
      · exact .inl (.inl (.inl (.inl (.inl
          ⟨x,⟨by linarith,by linarith⟩,by ring,by linarith⟩))))
      rcases h.1.eq_or_lt with h₂ | h₂
      · exact .inl (.inl (.inl (.inl (.inr
          ⟨x-1,⟨by linarith,by linarith⟩,by ring,by linarith⟩))))
      rcases h.2.2.2.eq_or_lt with h₃ | h₃
      · exact .inl (.inl (.inl (.inr
          ⟨y+1,⟨by linarith,by linarith⟩,by linarith,by ring⟩)))
      exact (hn ⟨by linarith,h₂,h₁,by linarith,.inr h₃⟩).elim
    · rcases h.1.eq_or_lt with h₆ | h₆
      · exact .inr ⟨1-y/2,⟨by linarith,by linarith⟩,by linarith,by ring⟩
      rcases h.2.2.eq_or_lt with h₅ | h₅
      · exact .inl (.inr ⟨y/2,⟨by linarith,by linarith⟩,by linarith,by ring⟩)
      have no : ¬ (0 < y ∨ x+y < 1) := fun hh =>
        hn ⟨h₆,by linarith,by linarith,h₅,hh⟩
      push Not at no
      exact .inl (.inl (.inr ⟨x-1,⟨by linarith,by linarith⟩,by ring,by linarith⟩))
  · rintro (((((h|h)|h)|h)|h)|h)
    all_goals
      obtain ⟨t,ht,rfl,rfl⟩ := h
      constructor
      · first
        | exact Or.inl ⟨by linarith [ht.1,ht.2],by linarith [ht.1,ht.2],
            by linarith [ht.1,ht.2],by linarith [ht.1,ht.2]⟩
        | exact Or.inr ⟨by linarith [ht.1,ht.2],by linarith [ht.1,ht.2],by linarith [ht.1,ht.2]⟩
      · rintro ⟨hx,hy,hz,hz',h|h⟩ <;> linarith [ht.1,ht.2]

end Poly.HexPlane
