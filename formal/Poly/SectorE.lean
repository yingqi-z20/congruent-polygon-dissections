module

public import Poly.SectorWidths

@[expose] public section

/-! The only remaining family has width three. Diameters with three
actions use the two different heads. Those with four use two short
heads and the two equal internal shifts. -/
noncomputable section
namespace Poly.Lift.Restrict
open scoped Classical

variable {d j : ℕ} {S : Table} {F : Bool → ℝ → ℕ} {a : RealActor} {L : ℝ}

structure Split (S : Table) (F : Bool → ℝ → ℕ) (L : ℝ) : Prop where
  short : First S F true L
  long : First S F false (S.w-L)
  lt : 2*L < S.w

theorem Split.window (H : Split S F L) : Window S F true L :=
  ⟨H.short,H.long.full⟩

theorem Split.both (h : Split S F L) : ShortBoth S F := by
  have hh (b : Bool) (t : ℝ) (h₁ : First S F b t) (h₂ : t < S.w) : ¬ Full S F b := by
    intro he
    have := h₁.drop h₂
    rw [he _ h₁.pos.le h₂] at this
    contradiction
  rintro (_|_)
  · exact hh _ _ h.long (by linarith [h.short.pos])
  · exact hh _ _ h.short (by linarith [h.short.pos,h.lt])

theorem codesE3 (h : S.w = 3*L) (b a c e : Bool)
    (he : S.state d j = {(b,0,a),(b,S.w,c),(!b,S.w-L,e)}) :
    Codes S d j .E L := by
  let U : State := [(b,0,a),(b,3,c),(!b,2,e)]
  have hu : U ∈ states .E := by
    rw [states]
    exact List.mem_append.mpr (Or.inl (List.mem_flatMap.mpr ⟨b,bits_mem _,
      List.mem_flatMap.mpr ⟨a,bits_mem _,List.mem_flatMap.mpr ⟨c,bits_mem _,
        List.mem_map.mpr ⟨e,bits_mem _,rfl⟩⟩⟩⟩))
  refine ⟨U,hu,?_⟩
  norm_num [U,he,decode,inflate,coord,Kind.w,show S.w-L=2*L by linarith,h]
  ring_nf

theorem codesE4 (a b c e : Bool)
    (he : S.state d j = {(false,0,a),(true,0,b),(false,L,c),(true,L,e)}) :
    Codes S d j .E L := by
  let U : State := [(false,0,a),(true,0,b),(false,1,c),(true,1,e)]
  have hu : U ∈ states .E := by
    rw [states]
    exact List.mem_append.mpr (Or.inr (List.mem_flatMap.mpr ⟨a,bits_mem _,
      List.mem_flatMap.mpr ⟨b,bits_mem _,List.mem_flatMap.mpr ⟨c,bits_mem _,
        List.mem_map.mpr ⟨e,bits_mem _,rfl⟩⟩⟩⟩))
  exact ⟨U,hu,by simp [U,he,decode,inflate]⟩

namespace Ends
variable (E : Ends S d j F) (H : Profile S d F) (hd : Double F)
    (R : Split S F L)

include H hd R

theorem short_heads (h : 2 ≤ E.rest.card) (b : Bool) : E.head b = true := by
  have h₀ (b) : First S F (E.head b) (if E.head b then L else S.w-L) := by
    cases E.head b
    · exact R.long
    · exact R.short
  have hh := E.high_sum H hd (h₀ b) (h₀ (!b)) h
  by_contra he
  rw [ite_eq_right he] at hh
  split at hh <;> linarith [R.lt]

theorem trio_ends (ha : E.rest = {a}) (ht : TwinEq S F true L) :
    E.head (nEnd a) = false ∧ E.head (!nEnd a) = true ∧ a.2.1 = S.w-L := by
  have h₀ := E.first_single H hd ha (nEnd a)
  have h₁ := E.first_single H hd ha (!nEnd a)
  rw [nEnd_delay] at h₀
  rw [pEnd_delay] at h₁
  have h₂ : E.head (nEnd a) ≠ E.head (!nEnd a) := by
    have hh := E.trio_diff H hd R.both ha
    cases nEnd a
    · exact hh
    · exact hh.symm
  cases he : E.head (nEnd a)
  · rw [he] at h₀ h₂
    exact ⟨rfl,by cases h : E.head (!nEnd a); exact (h₂ h.symm).elim; rfl,
      h₀.unique R.long⟩
  · rw [he] at h₀
    have h₃ := h₀.unique R.short
    have hz : 0 ≤ S.w-L := R.long.pos.le
    have hw : S.w-L < S.w := sub_lt_self _ R.short.pos
    have h₄ := E.trio_eqn H ha (nEnd a) hz hw
    rw [he,nEnd_side,nEnd_delay,h₃] at h₄
    have h₅ := ht _ hz hw
    rw [sub_self,hd,h₄] at h₅
    contradiction

theorem trio_strip (ha : E.rest = {a}) (ht : TwinEq S F true L)
    (z : ℝ) (hz : L ≤ z) (hw : z < S.w) : F true z = 0 := by
  obtain ⟨_,he,hx⟩ := E.trio_ends H hd R ha ht
  have hh := E.trio_eqn H ha (!nEnd a) (R.short.pos.le.trans hz) hw
  rw [he,pEnd_side,pEnd_delay,hx,sub_sub_cancel,R.long.full _ (sub_nonneg.mpr hz)
    (by linarith)] at hh
  omega

theorem trio_code (ha : E.rest = {a}) (ht : TwinEq S F true L) (hw : S.w = 3*L) :
    Codes S d j .E L := by
  obtain ⟨he,hf,hx⟩ := E.trio_ends H hd R ha ht
  let b := nEnd a
  have h : S.state d j = insert (E.main (!b)) (insert (E.main b) {a}) := by
    rw [E.state_eq,ha]
    cases b
    · exact Finset.insert_comm ..
    · rfl
  apply codesE3 hw b (E.main (!b)).2.2 (E.main b).2.2 a.2.2
  have h₀ : E.main (!b) = (b,0,(E.main (!b)).2.2) := by
    simpa only [Bool.not_not,b] using E.head_n hf
  have h₁ : a = (!b,S.w-L,a.2.2) := Prod.ext (by simp [b,nEnd]) (Prod.ext hx rfl)
  exact h.trans (congrArg₂ Insert.insert h₀ (congrArg₂ Insert.insert (E.head_p he)
    (congrArg (fun x => ({x} : Finset RealActor)) h₁)))

theorem four_code (h : 2 ≤ E.rest.card) : Codes S d j .E L := by
  have he := E.short_heads H hd R h
  obtain ⟨c,e,h₁⟩ := E.twins H hd R.window he h
  apply codesE4 (E.main true).2.2 (E.main false).2.2 c e
  rw [E.state_eq,h₁,Finset.insert_comm]
  exact congrArg₂ Insert.insert (E.head_n (he true))
    (congrArg₂ Insert.insert (E.head_n (he false)) rfl)

end Ends

theorem Profile.patternE (H : Profile S d F) (hd : Double F)
    (R : Split S F L) : Pattern S d .E L := by
  obtain ⟨i,a,ha⟩ := H.trio R.both
  obtain ⟨j,hj⟩ := H.high (H.rest_pos R.both)
  have hcard := (H.ends j).rest_card H
  have hh : 2 ≤ (H.ends j).rest.card := by omega
  have he := (H.ends j).short_heads H hd R hh
  have ht := (H.ends j).twin_eqn H hd R.window he hh
  have hstrip := (H.ends i).trio_strip H hd R ha ht
  have hp := R.short.pos
  have hw : S.w = 3*L := by
    apply le_antisymm
    · by_contra! h
      have h₀ := ht (2*L) (by linarith) (by linarith)
      rw [hstrip _ (by linarith) (by linarith),hstrip _ (by linarith) (by linarith),
        H.neg _ _ (by linarith)] at h₀
      contradiction
    · by_contra! h
      have h₀ := ht (S.w-L) R.long.pos.le (by linarith)
      rw [R.short.full (S.w-L-L) (by linarith [R.lt]) (by linarith),sub_self,hd] at h₀
      omega
  refine ⟨⟨hp,Or.inl (by simpa [Kind.w] using hw)⟩,fun n => ?_⟩
  by_cases hs : (H.ends n).rest.card = 1
  · obtain ⟨x,hx⟩ := Finset.card_eq_one.mp hs
    exact (H.ends n).trio_code H hd R hx ht hw
  have := H.rest_pos R.both n
  have := (H.ends n).rest_card H
  exact (H.ends n).four_code H hd R (by omega)

end Poly.Lift.Restrict
