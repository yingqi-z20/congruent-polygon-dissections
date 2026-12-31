module

public import Poly.SectorTwins

@[expose] public section

/-! If neither profile covers the full interval, the two initial
lengths are distinct and add up to the width. We use the exact
equations at the first and complementary delays. -/
noncomputable section
namespace Poly.Lift.Restrict
open scoped Classical

variable {d j : ℕ} {S : Table} {F : Bool → ℝ → ℕ} {a : RealActor}
variable {L M : ℝ} {c : Bool}

theorem Profile.half_conflict (H : Profile S d F) (hd : Double F) (hn : ShortBoth S F)
    (h : ∀ b z, 0 ≤ z → z < S.w/2 → F b z = 2) : False := by
  obtain ⟨j,hj⟩ := H.high (H.rest_pos hn)
  let E := H.ends j
  have hcard := E.rest_card H
  obtain ⟨u,hu⟩ := E.first_exists H hd false
  obtain ⟨v,hv⟩ := E.first_exists H hd true
  have hs := E.high_lt H hd hu hv (by omega)
  have hh (b : Bool) (x : ℝ) (hx : First S F b x) : S.w/2 ≤ x := by
    by_contra! he
    have hd' := hx.drop (hx.short (hn b))
    rw [h _ _ hx.pos.le he] at hd'
    contradiction
  linarith [hh _ _ hu,hh _ _ hv]

theorem Ends.trio_diff (E : Ends S d j F) (H : Profile S d F) (hd : Double F)
    (hn : ShortBoth S F) (hr : E.rest = {a}) : E.head false ≠ E.head true := by
  intro he
  have h₀ := E.first_single H hd hr false
  have h₁ := E.first_single H hd hr true
  rw [← he] at h₁
  have eq := h₀.unique h₁
  have hc := delay_other S.w false a
  change delay S.w true a = _ at hc
  have e₀ : delay S.w false a = S.w/2 := by linarith
  have e₁ : delay S.w true a = S.w/2 := by linarith
  rw [e₀] at h₀
  apply H.half_conflict hd hn
  intro b z hz hw
  have hz' : 0 ≤ z+S.w/2 := by linarith [H.pos]
  have hw' : z+S.w/2 < S.w := by linarith
  have ha := E.trio_eqn H hr false hz' hw'
  have hb := E.trio_eqn H hr true hz' hw'
  rw [← he,e₁,add_sub_cancel_right] at hb
  rw [e₀,add_sub_cancel_right] at ha
  have hh : F (a.1 ^^ false) z = F (a.1 ^^ true) z := by omega
  have hk := h₀.full z hz hw
  cases ha' : a.1 <;> rw [ha'] at hh <;>
    cases he' : E.head false <;> rw [he'] at hk <;> cases b <;> simp at hh <;> omega

theorem Profile.widths (H : Profile S d F) (hd : Double F) (hn : ShortBoth S F) :
    ∃ L M, First S F true L ∧ First S F false M ∧ L+M = S.w ∧ L ≠ M := by
  obtain ⟨i,a,ha⟩ := H.trio hn
  let E := H.ends i
  have hn' := E.trio_diff H hd hn ha
  have h₀ := E.first_single H hd ha false
  have h₁ := E.first_single H hd ha true
  have hh := delay_other S.w false a
  change delay S.w true a = _ at hh
  have he : ∃ L M, First S F true L ∧ First S F false M ∧ L+M = S.w := by
    cases ha' : E.head false <;> cases hb' : E.head true <;> rw [ha',hb'] at hn' <;>
      try contradiction
    · rw [ha'] at h₀
      rw [hb'] at h₁
      exact ⟨_,_,h₁,h₀,by linarith⟩
    · rw [ha'] at h₀
      rw [hb'] at h₁
      exact ⟨_,_,h₀,h₁,by linarith⟩
  obtain ⟨L,M,hL,hM,h⟩ := he
  refine ⟨L,M,hL,hM,h,?_⟩
  intro e
  apply H.half_conflict hd hn
  rintro (_|_) z hz hw
  · exact hM.full z hz (by linarith)
  · exact hL.full z hz (by linarith)

end Poly.Lift.Restrict
