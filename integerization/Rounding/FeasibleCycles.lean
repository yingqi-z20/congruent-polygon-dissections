module

public import Rounding.FeasibleRoute

@[expose] public section

/-! Two applications of the cut alternative. A fractional edge lies
on a circulation supported on the fractional edges. A nonzero edge
of a circulation lies on a unit circulation with agreeing signs. -/

noncomputable section
namespace Rounding.Graph.Routing
open Finset
open scoped Classical

variable {V E : Type} {G : Graph V E} {s : Finset E} {e : E} {f g F : E → ℝ}

def integral (x : ℝ) := ∃ n : ℤ, x = n

namespace integral

variable {x y : ℝ}

theorem zero : integral 0 := ⟨0,by simp⟩

theorem one : integral 1 := ⟨1,by simp⟩

theorem add (hx : integral x) (hy : integral y) : integral (x+y) := by
  obtain ⟨i,rfl⟩ := hx
  obtain ⟨j,rfl⟩ := hy
  exact ⟨i+j,by simp⟩

theorem sub (hx : integral x) (hy : integral y) : integral (x-y) := by
  obtain ⟨i,rfl⟩ := hx
  obtain ⟨j,rfl⟩ := hy
  exact ⟨i-j,by simp⟩

theorem mul (hx : integral x) (hy : integral y) : integral (x*y) := by
  obtain ⟨i,rfl⟩ := hx
  obtain ⟨j,rfl⟩ := hy
  exact ⟨i*j,by simp⟩

theorem sum {s : Finset E} {w : E → ℝ} (hw : ∀ i ∈ s, integral (w i)) :
    integral (∑ i ∈ s, w i) := by
  induction s using Finset.induction_on with
  | empty => simpa using zero
  | @insert a s ha ih =>
    rw [sum_insert ha]
    exact (hw a (mem_insert_self ..)).add (ih (fun i hi => hw i (mem_insert_of_mem hi)))

end integral

/-- Changing a flow along a balanced direction keeps its divergence. -/
theorem step_bal (hg : G.Bal s (g-f)) {c : E → ℝ} (hc : G.Bal s c) (d : ℝ) :
    G.Bal s ((fun i => g i + d*c i)-f) := by
  intro p
  have h (i) : ((fun i => g i + d*c i)-f) i = (g-f) i + d*c i := by
    simp only [Pi.sub_apply]
    ring
  simp only [h,add_mul,mul_assoc,sum_add_distrib,← mul_sum,hg p,hc p,mul_zero,add_zero]

theorem sub_bal (hF : G.Bal s (F-f)) (hg : G.Bal s (g-f)) :
    G.Bal s (F-g) := by
  intro p
  have he (i) (_ : i ∈ s) : (F-g) i * (p (G.dst i)-p (G.src i)) =
      (F-f) i * (p (G.dst i)-p (G.src i)) - (g-f) i * (p (G.dst i)-p (G.src i)) := by
    rw [← sub_mul,Pi.sub_apply,Pi.sub_apply,Pi.sub_apply,sub_sub_sub_cancel_right]
  rw [sum_congr rfl he,Finset.sum_sub_distrib,hF p,hg p,sub_zero]

theorem neg_bal (hc : G.Bal s g) : G.Bal s (-g) := by
  intro p
  simp only [Pi.neg_apply,neg_mul,Finset.sum_neg_distrib,hc p,neg_zero]

theorem fractional_cycle (hf : IsIntOn s f) (hg : G.Bal s (g-f))
    (he : e ∈ s) (hn : ¬integral (g e)) :
    ∃ c : E → ℝ, G.Bal s c ∧ c e = 1 ∧
      ∀ i ∈ s, c i ≠ 0 → ¬integral (g i) ∧ (c i = 1 ∨ c i = -1) := by
  let A (i) := ¬integral (g i)
  rcases cycle_or_cut G s e he A A with ⟨c,hc,hce,hrest⟩|⟨p,hp,hs,hd,hrest⟩
  · refine ⟨c,hc,hce,fun i hi hi' => ?_⟩
    by_cases h : i=e
    · subst i
      exact ⟨hn,.inl hce⟩
    rcases hrest i hi h with h'|⟨h',ha⟩|⟨h',ha⟩
    · exact (hi' h').elim
    · exact ⟨ha,.inl h'⟩
    · exact ⟨ha,.inr h'⟩
  have hp' (v) : integral (p v) := (hp v).elim
    (fun h => h.symm ▸ integral.zero) (fun h => h.symm ▸ integral.one)
  let w (i) := (g-f) i * (p (G.dst i) - p (G.src i))
  have hw (i) (hi : i ∈ s.erase e) : integral (w i) := by
    obtain ⟨hne,hi⟩ := mem_erase.mp hi
    by_cases h : integral (g i)
    · exact (h.sub (hf i hi)).mul ((hp' _).sub (hp' _))
    obtain ⟨h₁,h₂⟩ := hrest i hi hne
    have hx := le_antisymm (h₁ h) (h₂ h)
    simpa [w,hx] using integral.zero
  have ht : (∑ i ∈ s.erase e, w i) + w e = 0 := (sum_erase_add s w he).trans (hg p)
  have hv : w e = f e - g e := by simp [w,hs,hd]
  have hi : integral (f e) := hf e he
  have heq : g e = f e + ∑ i ∈ s.erase e, w i := by linarith
  exact (hn (heq.symm ▸ hi.add (integral.sum hw))).elim

theorem forward_cycle (hg : G.Bal s g) (he : e ∈ s) (h : 0 < g e) :
    ∃ c : E → ℝ, G.Bal s c ∧ c e = 1 ∧
      ∀ i ∈ s, c i = 0 ∨ (c i = 1 ∧ 0 < g i) ∨ (c i = -1 ∧ g i < 0) := by
  rcases cycle_or_cut G s e he (fun i => 0 < g i) (fun i => g i < 0)
    with ⟨c,hc,hce,hrest⟩|⟨p,_,hs,hd,hrest⟩
  · refine ⟨c,hc,hce,fun i hi => ?_⟩
    by_cases h' : i=e
    · subst i
      exact .inr (.inl ⟨hce,h⟩)
    exact hrest i hi h'
  have ha : g e * (p (G.dst e) - p (G.src e)) < 0 := by rw [hs,hd]; linarith
  suffices ht : (∑ i ∈ s, g i * (p (G.dst i)-p (G.src i))) < 0 from
    ((hg p).not_lt ht).elim
  refine Finset.sum_neg' ?_ ⟨e,he,ha⟩
  intro i hi
  by_cases h' : i=e
  · exact h'.symm ▸ ha.le
  obtain ⟨h₁,h₂⟩ := hrest i hi h'
  rcases lt_trichotomy 0 (g i) with hp|hp|hp
  · exact mul_nonpos_of_nonneg_of_nonpos hp.le (sub_nonpos.mpr (h₁ hp))
  · rw [← hp,zero_mul]
  · exact mul_nonpos_of_nonpos_of_nonneg hp.le (sub_nonneg.mpr (h₂ hp))

theorem directed_cycle (hg : G.Bal s g) (he : e ∈ s) (h : g e ≠ 0) :
    ∃ c : E → ℝ, G.Bal s c ∧ c e ≠ 0 ∧
      ∀ i ∈ s, c i = 0 ∨ (c i = 1 ∧ 0 < g i) ∨ (c i = -1 ∧ g i < 0) := by
  rcases lt_or_gt_of_ne h with hn|hp
  · obtain ⟨c,hc,hce,hrest⟩ := forward_cycle (neg_bal hg) he (neg_pos.mpr hn)
    refine ⟨-c,neg_bal hc,by simp [hce],fun i hi => ?_⟩
    rcases hrest i hi with h₀|⟨h₀,hp⟩|⟨h₀,hp⟩
    · exact .inl (by simp [h₀])
    · exact .inr (.inr ⟨by simp [h₀],by simpa using hp⟩)
    · exact .inr (.inl ⟨by simp [h₀],by simpa using hp⟩)
  obtain ⟨c,hc,hce,hrest⟩ := forward_cycle hg he hp
  exact ⟨c,hc,hce.trans_ne one_ne_zero,hrest⟩

end Rounding.Graph.Routing
