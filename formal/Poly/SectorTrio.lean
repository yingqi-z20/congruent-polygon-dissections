module

public import Poly.SectorEnds

@[expose] public section

/-! If neither profile covers the whole interval, a pair of diameter
ends with just three actions forces both profiles to start at 2.
The proof uses only the values at the first delays. -/
noncomputable section
namespace Poly.Lift.Restrict
open scoped Classical

variable {d j : ℕ} {S : Table} {F : Bool → ℝ → ℕ} {b : Bool} {a r : RealActor}

def nEnd (a : RealActor) : Bool := !a.1

@[simp] theorem nEnd_side (a : RealActor) : (a.1 ^^ nEnd a) = true := by
  cases h : a.1 <;> simp [nEnd,h]

@[simp] theorem pEnd_side (a : RealActor) : (a.1 ^^ (!nEnd a)) = false := by
  cases h : a.1 <;> simp [nEnd,h]

@[simp] theorem nEnd_delay (w : ℝ) (a : RealActor) : delay w (nEnd a) a = a.2.1 :=
  delay_same _ _

@[simp] theorem pEnd_delay (w : ℝ) (a : RealActor) :
    delay w (!nEnd a) a = w-a.2.1 := by rw [delay_other,nEnd_delay]

def ShortBoth (S : Table) (F : Bool → ℝ → ℕ) : Prop := ∀ b, ¬ Full S F b

theorem Profile.rest_pos (H : Profile S d F) (hn : ShortBoth S F) (j : ℕ) :
    3 ≤ (S.state d j).card := by
  have h : (H.ends j).rest ≠ ∅ := fun he =>
    hn _ ((H.ends j).empty_full H he false)
  have := (H.ends j).rest_card H
  have := Finset.card_pos.mpr (Finset.ne_empty_iff_nonempty.mp h)
  omega

theorem Profile.trio (H : Profile S d F) (hn : ShortBoth S F) :
    ∃ i a, (H.ends i).rest = {a} := by
  obtain ⟨i,hi⟩ := H.low
  have h₀ := H.rest_pos hn i
  have h₁ := (H.ends i).rest_card H
  exact ⟨i,Finset.card_eq_one.mp (by omega)⟩

namespace Ends
variable (E : Ends S d j F)

theorem trio_eqn (H : Profile S d F) (hr : E.rest = {a}) (b : Bool)
    {z : ℝ} (hz : 0 ≤ z) (hw : z < S.w) :
    F (E.head b) z + F (a.1 ^^ b) (z - delay S.w b a) = 2 := by
  simpa [hr,cost] using E.eqn H b hz hw

theorem trio_lt (H : Profile S d F) (hn : ShortBoth S F) (hr : E.rest = {a}) (b : Bool) :
    delay S.w b a < S.w := by
  by_contra! h
  apply hn (E.head b)
  intro z hz hw
  have hh := E.trio_eqn H hr b hz hw
  rwa [H.neg _ _ (sub_neg.mpr (hw.trans_le h)), add_zero] at hh

theorem trio_pos (H : Profile S d F) (hn : ShortBoth S F) (hr : E.rest = {a}) (b : Bool) :
    0 < delay S.w b a := by
  have := E.trio_lt H hn hr (!b)
  rw [delay_other] at this
  linarith

theorem head_true (hc : F false 0 = 0) (b : Bool) : E.head b = true := by
  have h : F (E.head b) 0 ≠ 0 := E.active b
  cases he : E.head b
  · exact (h (he.symm ▸ hc)).elim
  · rfl

theorem extra_at (H : Profile S d F) (hc : F false 0 = 0)
    {v : ℝ} (hv : 0 < v) (hw : v < S.w) (hn : ∀ z, 0 ≤ z → z < v → F true z = 2)
    (hp : F false (2*v-S.w) = 2) (ha : a ∈ E.rest) : a.2.1 = v := by
  have hb := H.bound _ _ (E.rest_mem ha)
  have hp' : 0 ≤ 2*v-S.w := by
    by_contra! he
    rw [H.neg _ _ he] at hp
    contradiction
  apply le_antisymm
  · by_contra! h
    let z := 2*v-a.2.1
    have hz : 0 ≤ z := by unfold z; linarith
    have ht : z < v := by unfold z; linarith
    have hh : F (E.head (!nEnd a)) z = 2 := by rw [E.head_true hc]; exact hn z hz ht
    have he := E.conflict H hz (ht.trans hw) ha hh
    rw [cost,pEnd_side,pEnd_delay,show z - (S.w-a.2.1) = 2*v-S.w by unfold z; ring,hp] at he
    contradiction
  · by_contra! h
    have hh : F (E.head (nEnd a)) a.2.1 = 2 := by rw [E.head_true hc]; exact hn _ hb.1 h
    have he := E.conflict H hb.1 (h.trans hw) ha hh
    rw [cost,nEnd_side,nEnd_delay,sub_self,hn 0 le_rfl hv] at he
    contradiction

end Ends

theorem Profile.both_start (H : Profile S d F) (hn : ShortBoth S F) (h₀ : F true 0 = 2) :
    F false 0 = 2 := by
  by_contra hc
  obtain ⟨i,x,hx⟩ := H.trio hn
  let E := H.ends i
  have hhead (b : Bool) : E.head b = true := by
    have h := E.trio_eqn H hx b (le_refl 0) H.pos
    rw [H.neg _ _ (sub_neg.mpr (E.trio_pos H hn hx b)),add_zero] at h
    cases he : E.head b
    · exact (hc (he ▸ h)).elim
    · rfl
  let v := x.2.1
  have hv := E.trio_pos H hn hx (nEnd x)
  have hw := E.trio_lt H hn hx (nEnd x)
  rw [nEnd_delay] at hv hw
  have hN (z : ℝ) (hz : 0 ≤ z) (hz' : z < S.w) : F true z + F true (z-v) = 2 := by
    have h := E.trio_eqn H hx (nEnd x) hz hz'
    rwa [hhead,nEnd_side,nEnd_delay] at h
  have hP (z : ℝ) (hz : 0 ≤ z) (hz' : z < S.w) :
      F true z + F false (z-(S.w-v)) = 2 := by
    have h := E.trio_eqn H hx (!nEnd x) hz hz'
    rwa [hhead,pEnd_side,pEnd_delay] at h
  have hinit (z : ℝ) (hz : 0 ≤ z) (hz' : z < v) : F true z = 2 := by
    have h := hN z hz (hz'.trans hw)
    rwa [H.neg _ _ (sub_neg.mpr hz'),add_zero] at h
  have hp : F false (2*v-S.w) = 2 := by
    have n := hN v hv.le hw
    rw [sub_self,h₀] at n
    have p := hP v hv.le hw
    rw [show v-(S.w-v) = 2*v-S.w by ring] at p
    omega
  have hg : 0 < 2*v-S.w := by
    by_contra! h
    rcases h.eq_or_lt with e|e
    · exact hc (e ▸ hp)
    · rw [H.neg _ _ e] at hp
      contradiction
  have hc₀ : F false 0 = 0 := by
    have h := hP (S.w-v) (by change v < S.w at hw; linarith) (by change 0 < v at hv; linarith)
    rw [sub_self,hinit _ (by change v < S.w at hw; linarith) (by linarith)] at h
    omega
  obtain ⟨j,hj⟩ := H.high (H.rest_pos hn)
  let D := H.ends j
  have hhit (a : RealActor) (ha : a ∈ D.rest) : cost S.w F false v a = 2 := by
    have he := D.extra_at H hc₀ hv hw hinit hp ha
    change a.2.1 = v at he
    unfold cost delay
    cases h : a.1
    · simpa [he,show v-(S.w-v) = 2*v-S.w by ring] using hp
    · simp [he,h₀]
  have hh : D.rest.card ≤ 1 := by
    refine Finset.card_le_one.mpr fun a ha b hb =>
      H.unique hv.le hw (D.rest_mem ha) (D.rest_mem hb) (hhit a ha) ((hhit b hb).trans_ne (by decide))
  have := D.rest_card H
  omega

end Poly.Lift.Restrict
