module
public import Hepta.LiftPair

@[expose] public section
noncomputable section
namespace Hepta.Gr
open Finset

/-! The three-against-two determinant. Only the coefficient at grade
zero and the two-term norm identity are needed when some grades differ. -/
variable {x y z u v : R} {a b c d e : ℚ}

private theorem split_pair (hx : Pulse x) (hy : Pulse y) (hz : Pulse z)
    (hu : Pulse u) (hv : Pulse v) (ha : At x a) (hb : At y a)
    (hc : At z c) (hd : At u d) (he : At v e) (hac : a ≠ c)
    (h : N (x+y+z) = N (u+v)) : N (x^7+y^7+z^7) = N (u^7+v^7) := by
  have hxy := ha.add hb
  by_cases hde : d = e
  · subst e
    have hg : At (N (x+y+z)) 0 := h.symm ▸ (hd.add he).norm
    have hr : takeAt c (x+y+z) ≠ 0 := by rw [map_add,hxy.skip hac.symm,hc.get,zero_add]; exact hz.ne
    have hh := (one_grade hg hr).skip hac
    rw [map_add,hxy.get,hc.skip hac,add_zero] at hh
    rw [hh,zero_add] at h
    have hp : Pulse (u+v) := h.symm.trans hz.N_eq
    rw [eq_neg_of_add_eq_zero_left hh,Odd.neg_pow (by decide : Odd 7),neg_add_cancel,zero_add,
      pair_seven hu hv hp,(hz.pow _).N_eq,(hp.pow _).N_eq]
  · have hr := congrArg (takeAt 0) h
    rw [take_pair hxy hc hac,take_pair hd he hde,hz.N_eq,hu.N_eq,hv.N_eq] at hr
    have hp : Pulse (x+y) := add_right_cancel hr
    rw [pair_seven hx hy hp]
    exact N_pair_pow hp hz hu hv h 7

private theorem three_distinct (hx : Pulse x) (hy : Pulse y) (hz : Pulse z)
    (hu : Pulse u) (hv : Pulse v) (ha : At x a) (hb : At y b)
    (hc : At z c) (hd : At u d) (he : At v e) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (h : N (x+y+z) = N (u+v)) : False := by
  by_cases hde : d = e
  · subst e
    have hg : At (N (x+y+z)) 0 := h.symm ▸ (hd.add he).norm
    have hr : takeAt a (x+y+z) ≠ 0 := by
      rw [map_add,map_add,ha.get,hb.skip hab,hc.skip hac,add_zero,add_zero]
      exact hx.ne
    have hh := (one_grade hg hr).skip hab.symm
    rw [map_add,map_add,ha.skip hab.symm,hb.get,hc.skip hbc,zero_add,add_zero] at hh
    exact hy.ne hh
  · have hr := congrArg (takeAt 0) h
    rw [take_three ha hb hc hab hac hbc,take_pair hd he hde,
      hx.N_eq,hy.N_eq,hz.N_eq,hu.N_eq,hv.N_eq] at hr
    norm_num at hr

theorem lift_three (hx : Pulse x) (hy : Pulse y) (hz : Pulse z)
    (hu : Pulse u) (hv : Pulse v) (ha : At x a) (hb : At y b)
    (hc : At z c) (hd : At u d) (he : At v e)
    (hne : ¬(a = b ∧ a = c ∧ d = e)) (h : N (x+y+z) = N (u+v)) :
    N (x^7+y^7+z^7) = N (u^7+v^7) := by
  by_cases hab : a = b
  · subst b
    by_cases hac : a = c
    · subst c
      have hde : d ≠ e := fun hde => hne ⟨rfl,rfl,hde⟩
      exact (pair_not_flat hu hv hd he hde (h ▸ ((ha.add hb).add hc).norm)).elim
    · exact split_pair hx hy hz hu hv ha hb hc hd he hac h
  by_cases hac : a = c
  · subst c
    rw [add_right_comm] at h ⊢
    exact split_pair hx hz hy hu hv ha hc hb hd he hab h
  by_cases hbc : b = c
  · subst c
    rw [add_assoc, add_comm] at h ⊢
    exact split_pair hy hz hx hu hv hb hc ha hd he (Ne.symm hab) h
  exact (three_distinct hx hy hz hu hv ha hb hc hd he hab hac hbc h).elim

def Uniform {ι : Type*} (d : ι → ℚ) (s : Finset ι) :=
  ∀ i ∈ s, ∀ j ∈ s, d i = d j

theorem lift_three_sums {ι : Type*} {f : ι → R} {w : ι → ℚ} {s t : Finset ι}
    (hs : s.card = 3) (ht : t.card = 2)
    (hp : ∀ i, Pulse (f i)) (hg : ∀ i, At (f i) (w i))
    (hne : ¬(Uniform w s ∧ Uniform w t))
    (h : N (∑ i ∈ s, f i) = N (∑ i ∈ t, f i)) :
    N (∑ i ∈ s, f i ^ 7) = N (∑ i ∈ t, f i ^ 7) := by
  classical
  obtain ⟨i,j,k,hij,hik,hjk,rfl⟩ := card_eq_three.mp hs
  obtain ⟨l,r,hlr,rfl⟩ := card_eq_two.mp ht
  simp [hij,hik,hjk,hlr,← add_assoc] at h ⊢
  apply lift_three (hp i) (hp j) (hp k) (hp l) (hp r) (hg i) (hg j) (hg k) (hg l) (hg r) _ h
  rintro ⟨h₁,h₂,h₃⟩
  exact hne (by simp [Uniform,← h₁,← h₂,← h₃])

end Hepta.Gr
