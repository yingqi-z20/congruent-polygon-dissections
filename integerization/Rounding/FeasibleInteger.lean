module

public import Rounding.FeasibleCost

@[expose] public section

/-! Integral feasibility. Move to a consecutive integer endpoint on a
fractional circulation, in the direction where total error does not
increase. Each step reduces the number of fractional edges. -/

noncomputable section
namespace Rounding.Graph.Routing
open Finset
open scoped Classical

variable {V E : Type} {G : Graph V E} {s : Finset E} {e : E}
  {f lo hi g : E → ℝ}

def fractional (s : Finset E) (g : E → ℝ) := s.filter fun i => ¬integral (g i)

private theorem choose_sign (hf : IsIntOn s f) (hg : G.Bal s (g-f))
    (he : e ∈ s) (hn : ¬integral (g e)) (a : E → ℝ) :
    ∃ c : E → ℝ, G.Bal s c ∧ c e ≠ 0 ∧
      (∀ i ∈ s, c i ≠ 0 → ¬integral (g i) ∧ (c i=1 ∨ c i= -1)) ∧
      ∑ i ∈ s, a i * c i ≤ 0 := by
  obtain ⟨c,hc,hce,hrest⟩ := fractional_cycle hf hg he hn
  rcases le_total (∑ i ∈ s, a i*c i) 0 with h|h
  · exact ⟨c,hc,hce.trans_ne one_ne_zero,hrest,h⟩
  refine ⟨-c,neg_bal hc,by simp [hce],?_,?_⟩
  · intro i hi hn'
    obtain ⟨h₁,h₂⟩ := hrest i hi (by simpa using hn')
    exact ⟨h₁,h₂.elim (fun ht => .inr (by simp [ht])) (fun ht => .inl (by simp [ht]))⟩
  rw [show (∑ i ∈ s, a i * (-c) i) = -(∑ i ∈ s, a i*c i) by
    simp only [Pi.neg_apply,mul_neg,Finset.sum_neg_distrib]]
  exact neg_nonpos.mpr h

private theorem round_step (hf : IsIntOn s f) (hl : IsIntOn s lo) (hh : IsIntOn s hi)
    (hb : ∀ i ∈ s, lo i ≤ hi i) (hg : G.Bal s (g-f)) (he : e ∈ s) (hn : ¬integral (g e)) :
    ∃ w : E → ℝ, G.Bal s (w-f) ∧ total s lo hi w ≤ total s lo hi g ∧
      (fractional s w).card < (fractional s g).card := by
  let a (i) := slope (lo i) (hi i) (g i)
  obtain ⟨c,hc,hce,hfrac,hs⟩ := choose_sign hf hg he hn a
  let J := s.filter (fun i => c i ≠ 0)
  have hJ : J.Nonempty := ⟨e,mem_filter.mpr ⟨he,hce⟩⟩
  obtain ⟨j,hj,hmin⟩ := exists_min_image J (fun i => dist (g i) (c i)) hJ
  obtain ⟨hj,hcj⟩ := mem_filter.mp hj
  let d := dist (g j) (c j)
  let w (i) := g i + d*c i
  have hd : 0 < d := dist_pos (hfrac j hj hcj).1 _
  have heq (i) (hi' : i ∈ s) :
      cost (lo i) (hi i) (w i) = cost (lo i) (hi i) (g i) + d * (a i*c i) := by
    by_cases hci : c i = 0
    · simp [w,hci]
    obtain ⟨hi₁,hi₂⟩ := hfrac i hi' hci
    have hle := hmin i (mem_filter.mpr ⟨hi',hci⟩)
    have hw := dist_bounds hi₂ hd.le hle
    refine (cost_affine (hl i hi') (hh i hi') (hb i hi') hi₁ hw).trans ?_
    simp only [a,d]
    ring
  refine ⟨w,step_bal hg hc d,?_,?_⟩
  · unfold total
    rw [sum_congr rfl heq,sum_add_distrib,← mul_sum]
    exact add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos hd.le hs)
  have hsub : fractional s w ⊆ fractional s g := by
    intro i hi'
    obtain ⟨hi',hwi⟩ := mem_filter.mp hi'
    refine mem_filter.mpr ⟨hi',?_⟩
    by_cases hci : c i = 0
    · simpa [w,hci] using hwi
    exact (hfrac i hi' hci).1
  have hj' := hfrac j hj hcj
  apply card_lt_card
  apply (ssubset_iff_of_subset hsub).mpr
  exact ⟨j,mem_filter.mpr ⟨hj,hj'.1⟩,
    fun h => (mem_filter.mp h).2 (dist_integer hj'.2)⟩

/-- The rounding step is valid for arbitrary initial total error. -/
theorem round_integral (hf : IsIntOn s f) (hl : IsIntOn s lo) (hh : IsIntOn s hi)
    (hb : ∀ i ∈ s, lo i ≤ hi i) (hg : G.Bal s (g-f)) :
    ∃ F : E → ℝ, IsIntOn s F ∧ G.Bal s (F-f) ∧ total s lo hi F ≤ total s lo hi g := by
  let P (n : ℕ) := ∃ w : E → ℝ, G.Bal s (w-f) ∧ total s lo hi w ≤ total s lo hi g ∧
    (fractional s w).card = n
  have h : ∃ n, P n := ⟨_,g,hg,le_rfl,rfl⟩
  obtain ⟨F,hF,hle,hcard⟩ := Nat.find_spec h
  refine ⟨F,fun i hi' => ?_,hF,hle⟩
  by_contra hn
  obtain ⟨w,hw,hw',hc⟩ := round_step hf hl hh hb hF hi' hn
  exact Nat.find_min h (hc.trans_eq hcard) ⟨w,hw,hw'.trans hle,rfl⟩

theorem integer_feasible (hf : IsIntOn s f) (hl : IsIntOn s lo) (hh : IsIntOn s hi)
    (hb : ∀ i ∈ s, lo i ≤ hi i) (hg : G.Bal s (g-f)) (herr : total s lo hi g < 1) :
    ∃ F : E → ℝ, IsIntOn s F ∧ G.Bal s (F-f) ∧
      (∀ i ∈ s, lo i ≤ F i ∧ F i ≤ hi i) ∧ ∀ i ∉ s, F i = f i := by
  obtain ⟨F,hI,hF,hc⟩ := round_integral hf hl hh hb hg
  let H (i) := if i ∈ s then F i else f i
  have heq (i) (hi' : i ∈ s) : H i = F i := ite_eq_left hi'
  refine ⟨H,fun i hi' => by rw [heq i hi']; exact hI i hi',?_,?_,fun i hi' => ite_eq_right hi'⟩
  · intro p
    refine Eq.trans (sum_congr rfl ?_) (hF p)
    intro i hi'
    simp only [Pi.sub_apply,heq i hi']
  intro i hi'
  rw [heq i hi']
  exact cost_lt_one (hl i hi') (hh i hi') (hI i hi') (hb i hi')
    ((cost_le_total _ _ _ hi').trans_lt (hc.trans_lt herr))

end Rounding.Graph.Routing
