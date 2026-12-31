module

public import Poly.SectorTwins

@[expose] public section

/-! With a full negative profile and two initial positive components,
the nonempty remainders have one midpoint or two opposite internal
shifts. Only the width range needed by the incidence check is retained. -/
noncomputable section
namespace Poly.Lift.Restrict
open scoped Classical

variable {d j : ℕ} {S : Table} {F : Bool → ℝ → ℕ} {a : RealActor}
variable {L : ℝ} {K : Kind}

theorem TwinEq.width_cases (h : TwinEq S F false L) (hf : Full S F true)
    (h₀ : First S F false L) (hl : 2*L < S.w) (hn : ∀ b z, z < 0 → F b z = 0) :
    S.w = 3*L ∨ 5*L ≤ S.w := by
  have hp := h₀.pos
  have pair (z : ℝ) (hz : 0 ≤ z) (hw : z < S.w-L) :
      F false z + F false (z-L) = 2 := by
    have hh := h z hz (by linarith)
    rwa [hn _ _ (sub_neg.mpr hw),add_zero] at hh
  have last (z : ℝ) (hz : S.w-2*L ≤ z) (hw : z < S.w-L) :
      F false z = 0 := by
    have hh := h (z+L) (by linarith) (by linarith)
    change _ + F true _ = 2 at hh
    rw [add_sub_cancel_right,hf _ (by linarith) (by linarith)] at hh
    omega
  have h₁ : 3*L ≤ S.w := by
    by_contra! e
    have hh := last (S.w-2*L) le_rfl (by linarith)
    rw [h₀.full _ (by linarith) (by linarith)] at hh
    contradiction
  rcases h₁.eq_or_lt with e|e
  · exact Or.inl e.symm
  right
  by_contra! he
  have h₂ : 4*L < S.w := by
    by_contra! hh
    have hz := last (2*L) (by linarith) (by linarith)
    have h' := pair (2*L) (by linarith) (by linarith)
    rw [hz,show 2*L-L = L by ring,h₀.drop (by linarith)] at h'
    contradiction
  have hz := last (S.w-2*L) le_rfl (by linarith)
  have hh := pair (S.w-2*L) (by linarith) (by linarith)
  have h' := pair (S.w-2*L-L) (by linarith) (by linarith)
  rw [h₀.full (S.w-2*L-L-L) (by linarith) (by linarith)] at h'
  omega

theorem codesC (hw : S.w = 2*L) (t a b c : Bool)
    (he : S.state d j = {(false,S.w,a),(true,S.w,b),(t,L,c)}) :
    Codes S d j .C L := by
  let U : State := [(false,2,a),(true,2,b),(t,1,c)]
  have hu : U ∈ states .C := by
    rw [states]
    exact List.mem_append.mpr (Or.inr (List.mem_flatMap.mpr ⟨t,bits_mem _,
      List.mem_flatMap.mpr ⟨a,bits_mem _,List.mem_flatMap.mpr ⟨b,bits_mem _,
        List.mem_map.mpr ⟨c,bits_mem _,rfl⟩⟩⟩⟩))
  refine ⟨U,hu,?_⟩
  norm_num [U,he,decode,inflate,coord,Kind.w,hw]

theorem codesD (hk : K = .D ∨ K = .D5) (hu : Scale K S.w L) (a b c e : Bool)
    (he : S.state d j =
      {(false,S.w,a),(true,S.w,b),(false,S.w-L,c),(true,S.w-L,e)}) :
    Codes S d j K L := by
  let U : State := [(false,K.w,a),(true,K.w,b),(false,K.w-1,c),(true,K.w-1,e)]
  have hU : U ∈ states K := by
    rcases hk with rfl|rfl <;> rw [states] <;>
      exact List.mem_append.mpr (Or.inr (List.mem_flatMap.mpr ⟨a,bits_mem _,
        List.mem_flatMap.mpr ⟨b,bits_mem _,List.mem_flatMap.mpr ⟨c,bits_mem _,
          List.mem_map.mpr ⟨e,bits_mem _,rfl⟩⟩⟩⟩))
  have hh : coord K S.w L (K.w-1) = S.w-L := by
    rcases hk with rfl|rfl
    · have h := hu.width.resolve_right fun h => (by decide : Kind.D ≠ Kind.D5) h.1
      norm_num [coord,Kind.w] at h ⊢
      linarith
    · norm_num [coord,Kind.w]
      ring
  refine ⟨U,hU,?_⟩
  simp [U,he,decode,inflate,hu.top,hh]

namespace Ends
variable (E : Ends S d j F) (H : Profile S d F) (hd : Double F)
    (hf : Full S F true)
include H hd hf

theorem positive_heads (h : E.rest.Nonempty) (b : Bool) : E.head b = false := by
  obtain ⟨x,hx⟩ := h
  cases he : E.head b with
  | false => rfl
  | true => exact (E.initial_not_full H hd hx b (he.symm ▸ hf)).elim

theorem middle_single (h₀ : First S F false L) (h : E.rest = {a}) :
    a.2.1 = L ∧ S.w = 2*L := by
  have hn : E.rest.Nonempty := ⟨a,by simp [h]⟩
  have h₁ := E.first_single H hd h (nEnd a)
  have h₂ := E.first_single H hd h (!nEnd a)
  rw [E.positive_heads H hd hf hn,nEnd_delay] at h₁
  rw [E.positive_heads H hd hf hn,pEnd_delay] at h₂
  exact ⟨h₁.unique h₀,by linarith [h₁.unique h₀,h₂.unique h₀]⟩

theorem middle_two (h₀ : First S F false L) (h : 2 ≤ E.rest.card) :
    2*L < S.w ∧ TwinEq S F false L := by
  have he := E.positive_heads H hd hf (Finset.card_pos.mp (by omega))
  have h₁ (b) : First S F (E.head b) L := by rw [he]; exact h₀
  have W : Window S F false L :=
    ⟨h₀,fun z hz hw => hf _ hz (by linarith [h₀.pos])⟩
  exact ⟨by linarith [E.high_lt H hd (h₁ false) (h₁ true) h],E.twin_eqn H hd W he h⟩

end Ends

namespace Profile
variable (H : Profile S d F) (hd : Double F) (hf : Full S F true)

include H

private theorem empty_base (h₀ : First S F false L) (hw : L < S.w) (hK : K ≠ .E)
    (E : Ends S d j F) (he : E.rest = ∅) : Codes S d j K L := by
  have hb (b : Bool) : E.head b = true := by
    cases e : E.head b
    · have h := E.empty_full H he b L h₀.pos.le hw
      rw [e,h₀.drop hw] at h
      contradiction
    · rfl
  apply codes_base hK (E.main true).2.2 (E.main false).2.2
  have h := E.state_eq
  rw [he,E.head_n (hb false),E.head_n (hb true)] at h
  exact h.trans (Finset.pair_comm ..)

include hd hf

theorem patternC (h₀ : First S F false L) (hL : S.w = 2*L) : Pattern S d .C L := by
  refine ⟨⟨h₀.pos,Or.inl (by simpa [Kind.w] using hL)⟩,fun i => ?_⟩
  let E := H.ends i
  rcases E.rest.eq_empty_or_nonempty with h|h
  · exact H.empty_base h₀ (by linarith [h₀.pos]) (by decide) E h
  have he := E.positive_heads H hd hf h
  have hcard : E.rest.card = 1 := by
    have := Finset.card_pos.mpr h
    by_contra hn
    linarith [(E.middle_two H hd hf h₀ (by omega)).1]
  obtain ⟨⟨t,x,c⟩,h₁⟩ := Finset.card_eq_one.mp hcard
  have hx : x = L := (E.middle_single H hd hf h₀ h₁).1
  apply codesC hL t (E.main false).2.2 (E.main true).2.2 c
  rw [E.state_eq,h₁,hx]
  exact congrArg₂ Insert.insert (E.head_p (he false))
    (congrArg₂ Insert.insert (E.head_p (he true)) rfl)

theorem patternD (h₀ : First S F false L) (hl : 2*L < S.w)
    (hk : K = .D ∨ K = .D5) (hu : Scale K S.w L) : Pattern S d K L := by
  refine ⟨hu,fun i => ?_⟩
  let E := H.ends i
  rcases E.rest.eq_empty_or_nonempty with h|h
  · exact H.empty_base h₀ (by linarith [h₀.pos]) (by rcases hk with rfl|rfl <;> decide) E h
  have he := E.positive_heads H hd hf h
  have hcard : 2 ≤ E.rest.card := by
    have := Finset.card_pos.mpr h
    by_contra hn
    obtain ⟨x,hx⟩ := Finset.card_eq_one.mp (show E.rest.card = 1 by omega)
    exact hl.ne ((E.middle_single H hd hf h₀ hx).2.symm)
  have W : Window S F false L := ⟨h₀,fun z hz hw => hf _ hz (by linarith [h₀.pos])⟩
  obtain ⟨c,e,h₁⟩ := E.twins H hd W he hcard
  apply codesD hk hu (E.main false).2.2 (E.main true).2.2 c e
  rw [E.state_eq,h₁]
  exact congrArg₂ Insert.insert (E.head_p (he false))
    (congrArg₂ Insert.insert (E.head_p (he true)) rfl)

theorem patternCD : ∃ K u, Pattern S d K u := by
  obtain ⟨j,hj⟩ := H.extra
  let E := H.ends j
  have hm := E.rest_card H
  have hp := E.positive_heads H hd hf (Finset.card_pos.mp (by omega)) false
  obtain ⟨L,hL⟩ := E.first_exists H hd false
  rw [hp] at hL
  by_cases hs : E.rest.card = 1
  · obtain ⟨x,hx⟩ := Finset.card_eq_one.mp hs
    exact ⟨.C,L,H.patternC hd hf hL (E.middle_single H hd hf hL hx).2⟩
  obtain ⟨hl,h⟩ := E.middle_two H hd hf hL (by omega)
  rcases h.width_cases hf hL hl H.neg with e|e
  · exact ⟨.D,L,H.patternD hd hf hL hl (Or.inl rfl)
      ⟨hL.pos,Or.inl (by simpa [Kind.w] using e)⟩⟩
  · exact ⟨.D5,L,H.patternD hd hf hL hl (Or.inr rfl) ⟨hL.pos,Or.inr ⟨rfl,e⟩⟩⟩

end Profile
end Poly.Lift.Restrict
