module

public import Poly.SectorFirst

@[expose] public section

/-! Two or more internal shifts force one internal action on each
radius when both heads are short. The longer profile then fills
the remaining interval. -/
noncomputable section
namespace Poly.Lift.Restrict
open scoped Classical

variable {d j : ℕ} {S : Table} {F : Bool → ℝ → ℕ} {a r : RealActor}
variable {b c : Bool} {L : ℝ}

structure Window (S : Table) (F : Bool → ℝ → ℕ) (c : Bool) (L : ℝ) : Prop where
  first : First S F c L
  long : ∀ z, 0 ≤ z → z < S.w-L → F (!c) z = 2

def midShift (S : Table) (c : Bool) (L : ℝ) : ℝ := if c then L else S.w-L

def TwinEq (S : Table) (F : Bool → ℝ → ℕ) (c : Bool) (L : ℝ) : Prop :=
  ∀ z, 0 ≤ z → z < S.w →
    F c z + F c (z-L) + F (!c) (z-(S.w-L)) = 2

namespace Ends
variable (E : Ends S d j F) (H : Profile S d F) (hd : Double F)
    (W : Window S F c L) (he : ∀ b, E.head b = c)
include H hd W he

theorem pos_delay (ha : a ∈ E.rest) (b : Bool) : L ≤ delay S.w b a := by
  exact E.first_le H hd (by rw [he]; exact W.first) ha

theorem long_last (ha : a ∈ E.rest) (hr : r ∈ E.rest) (hne : a ≠ r)
    (hb : (a.1 ^^ b) = !c) : delay S.w b r < delay S.w b a := by
  rcases lt_or_gt_of_ne (E.different H hd ha hr hne b) with h|h
  · have hh : cost S.w F b (delay S.w b r) a = 2 := by
      rw [cost,hb]
      exact W.long _ (sub_nonneg.mpr h.le)
        (by linarith [E.extra_lt H hd hr b,E.pos_delay H hd W he ha b])
    apply False.elim
    exact hne (H.unique (E.extra_pos H hd hr b).le (E.extra_lt H hd hr b)
      (E.rest_mem ha) (E.rest_mem hr) hh (by rw [cost,sub_self,hd]; decide))
  · exact h

theorem distinct_radii (ha : a ∈ E.rest) (hr : r ∈ E.rest) (hne : a ≠ r) :
    a.1 ≠ r.1 := by
  intro e
  let q := a.1 ^^ (!c)
  have h : (a.1 ^^ q) = !c := by unfold q; cases a.1 <;> cases c <;> rfl
  have h' : (r.1 ^^ q) = !c := by rw [← e]; exact h
  exact lt_asymm (E.long_last H hd W he ha hr hne h) (E.long_last H hd W he hr ha hne.symm h')

theorem rest_two (hm : 2 ≤ E.rest.card) : E.rest.card = 2 := by
  have hi : Set.InjOn Prod.fst (↑E.rest : Set RealActor) := by
    intro a ha r hr eq
    exact of_not_not fun hn => E.distinct_radii H hd W he ha hr hn eq
  exact le_antisymm ((Finset.card_le_univ (E.rest.image Prod.fst)).trans_eq
    Fintype.card_bool |>.trans' (Finset.card_image_of_injOn hi).symm.le) hm

theorem short_eq (ha : a ∈ E.rest) (hb : (a.1 ^^ b) = c) :
    delay S.w b a = L := by
  have h₀ : First S F (E.head b) L := by rw [he]; exact W.first
  apply First.unique _ h₀
  apply E.earliest H hd b ha
  intro r hr
  by_cases hn : r = a
  · rw [hn]
  have h' : (r.1 ^^ b) = !c := by
    have hx := E.distinct_radii H hd W he hr ha hn
    rw [← hb]
    revert hx
    cases r.1 <;> cases a.1 <;> cases b <;> decide
  exact (E.long_last H hd W he hr ha hn h').le

theorem middle (ha : a ∈ E.rest) : a.2.1 = midShift S c L := by
  cases h : c
  · have heq : (a.1 ^^ a.1) = c := by simp [h]
    have hh := E.short_eq H hd W he ha heq
    rw [delay,Bool.xor_self,ite_eq_right (by decide : false ≠ true)] at hh
    change a.2.1 = S.w-L
    linarith
  · have heq : (a.1 ^^ nEnd a) = c := by simp [h]
    have hh := E.short_eq H hd W he ha heq
    rw [nEnd_delay] at hh
    exact hh

theorem twins (hm : 2 ≤ E.rest.card) :
    ∃ f g, E.rest = {(false,midShift S c L,f),(true,midShift S c L,g)} := by
  obtain ⟨x,y,hxy,heq⟩ := Finset.card_eq_two.mp (E.rest_two H hd W he hm)
  have hx : x ∈ E.rest := by simp [heq]
  have hy : y ∈ E.rest := by simp [heq]
  have hn := E.distinct_radii H hd W he hx hy hxy
  have h₁ := E.middle H hd W he hx
  have h₂ := E.middle H hd W he hy
  rcases x with ⟨s,u,f⟩
  rcases y with ⟨t,v,g⟩
  dsimp only at h₁ h₂ hn
  rw [heq,h₁,h₂]
  cases s <;> cases t
  · contradiction
  · exact ⟨f,g,rfl⟩
  · exact ⟨g,f,Finset.pair_comm ..⟩
  · contradiction

theorem twin_eqn (hm : 2 ≤ E.rest.card) : TwinEq S F c L := by
  obtain ⟨x,y,hxy⟩ := E.twins H hd W he hm
  intro z hz hw
  have h := E.eqn H false hz hw
  rw [hxy,he] at h
  cases c <;> simp [cost,midShift,delay] at h ⊢ <;> omega

end Ends

end Poly.Lift.Restrict
