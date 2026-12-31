module

public import Poly.SectorCode

@[expose] public section

/-! First loss of a terminal contribution. Exact one-sided readings
make the first delay a usable sample. No rationality of shifts or of
any polygon vertex is required. -/
noncomputable section
namespace Poly.Lift.Restrict
open scoped Classical

variable {d j : ℕ} {S : Table} {F : Bool → ℝ → ℕ} {a r : RealActor}
variable {b c : Bool} {L M : ℝ}

def Double (F : Bool → ℝ → ℕ) : Prop := ∀ b, F b 0 = 2

structure First (S : Table) (F : Bool → ℝ → ℕ) (c : Bool) (L : ℝ) : Prop where
  pos : 0 < L
  le : L ≤ S.w
  full : ∀ z, 0 ≤ z → z < L → F c z = 2
  drop : L < S.w → F c L = 0

theorem First.unique (h : First S F c L) (k : First S F c M) : L = M := by
  rcases lt_trichotomy L M with e|e|e
  · have := h.drop (e.trans_le k.le)
    rw [k.full L h.pos.le e] at this
    contradiction
  · exact e
  · have := k.drop (e.trans_le h.le)
    rw [h.full M k.pos.le e] at this
    contradiction

theorem First.short (h : First S F c L) (hn : ¬ Full S F c) : L < S.w :=
  h.le.lt_of_ne fun e => hn (fun z hz hw => h.full z hz (hw.trans_eq e.symm))

theorem Full.first (h : Full S F c) (hw : 0 < S.w) : First S F c S.w :=
  ⟨hw,le_rfl,h,fun he => (lt_irrefl _ he).elim⟩

namespace Ends
variable (E : Ends S d j F) (H : Profile S d F) (hd : Double F)

include H hd

theorem extra_pos (ha : a ∈ E.rest) (b : Bool) : 0 < delay S.w b a := by
  apply lt_of_le_of_ne (H.delay_nonneg b (E.rest_mem ha))
  intro he
  have h := E.conflict H (le_refl _) H.pos ha (hd (E.head b))
  rw [cost,← he,sub_zero,hd] at h
  contradiction

theorem extra_lt (ha : a ∈ E.rest) (b : Bool) : delay S.w b a < S.w := by
  have h := E.extra_pos H hd ha (!b)
  rwa [delay_other,sub_pos] at h

theorem different (ha : a ∈ E.rest) (hr : r ∈ E.rest) (hne : a ≠ r) (b : Bool) :
    delay S.w b a ≠ delay S.w b r := by
  intro he
  exact hne (H.unique (E.extra_pos H hd ha b).le (E.extra_lt H hd ha b)
    (E.rest_mem ha) (E.rest_mem hr) (by rw [cost,sub_self,hd])
    (by rw [cost,he,sub_self,hd];decide))

theorem earliest {x : RealActor} (b : Bool) (hx : x ∈ E.rest)
    (he : ∀ y ∈ E.rest, delay S.w b x ≤ delay S.w b y) :
    First S F (E.head b) (delay S.w b x) := by
  have ht := E.extra_lt H hd hx b
  have hp := E.extra_pos H hd hx b
  refine ⟨hp,ht.le,?_,?_⟩
  · intro z hz hz'
    have h := E.eqn H b hz (hz'.trans ht)
    rw [Finset.sum_eq_zero (fun a ha => H.before (hz'.trans_le (he a ha))),add_zero] at h
    exact h
  · intro _
    have h := E.eqn H b hp.le ht
    have h₀ := Finset.single_le_sum (f := cost S.w F b (delay S.w b x))
      (fun _ _ => Nat.zero_le _) hx
    rw [cost,sub_self,hd] at h₀
    omega

theorem first_single (h : E.rest = {a}) (b : Bool) :
    First S F (E.head b) (delay S.w b a) := by
  apply E.earliest H hd b (by simp [h])
  simp [h]

theorem first_exists (b : Bool) : ∃ L, First S F (E.head b) L := by
  rcases E.rest.eq_empty_or_nonempty with h|h
  · exact ⟨_,(E.empty_full H h b).first H.pos⟩
  obtain ⟨x,hx,he⟩ := Finset.exists_min_image E.rest (delay S.w b) h
  exact ⟨_,E.earliest H hd b hx he⟩

theorem first_lt (h : First S F (E.head b) L) (ha : a ∈ E.rest) : L < S.w := by
  obtain ⟨x,hx,he⟩ := Finset.exists_min_image E.rest (delay S.w b) ⟨a,ha⟩
  rw [h.unique (E.earliest H hd b hx he)]
  exact E.extra_lt H hd hx b

theorem first_le (h : First S F (E.head b) L) (ha : a ∈ E.rest) : L ≤ delay S.w b a := by
  obtain ⟨x,hx,he⟩ := Finset.exists_min_image E.rest (delay S.w b) ⟨a,ha⟩
  rw [h.unique (E.earliest H hd b hx he)]
  exact he a ha

theorem high_sum (h : First S F (E.head b) L) (g : First S F (E.head (!b)) M)
    (hm : 2 ≤ E.rest.card) : L+M < S.w := by
  obtain ⟨x,hx,y,hy,hne⟩ := Finset.one_lt_card.mp hm
  have hh (a : RealActor) (ha : a ∈ E.rest) : M ≤ S.w - delay S.w b a := by
    simpa only [delay_other] using E.first_le H hd g ha
  rcases lt_or_gt_of_ne (E.different H hd hx hy hne b) with e|e
  · linarith [E.first_le H hd h hx,hh y hy]
  · linarith [E.first_le H hd h hy,hh x hx]

theorem high_lt (h : First S F (E.head false) L) (g : First S F (E.head true) M)
    (hm : 2 ≤ E.rest.card) : L+M < S.w :=
  E.high_sum H hd h g hm

theorem initial_not_full (ha : a ∈ E.rest) (b : Bool) : ¬ Full S F (E.head b) := by
  intro h
  have := E.first_lt H hd (h.first H.pos) ha
  exact (lt_irrefl _ this)

end Ends

end Poly.Lift.Restrict
