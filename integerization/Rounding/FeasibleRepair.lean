module

public import Rounding.FeasibleLevel

@[expose] public section

/-! A feasible target with the same divergence allows a pointwise
repair. Charge each signed circulation step to the decrease of the
total error on the selected offending edge. -/

noncomputable section
namespace Rounding.Graph.Routing
open Finset
open scoped Classical

variable {V E : Type} {G : Graph V E} {s : Finset E} {e : E}
  {f lo hi g F : E → ℝ}

def score (s : Finset E) (lo hi F g : E → ℝ) :=
  ∑ i ∈ s, level (lo i) (hi i) (F i) (g i)

private theorem bad_positive {l h x : ℝ} (hb : l ≤ h) (hx : ¬(l ≤ x ∧ x ≤ h)) :
    0 < cost l h x := by
  rcases not_and_or.mp hx with h|h
  · have hx' := lt_of_not_ge h
    rw [cost_low hb hx'.le]
    exact sub_pos.mpr hx'
  have hx' := lt_of_not_ge h
  rw [cost_high hb hx'.le]
  exact sub_pos.mpr hx'

private theorem decrease {w : E → ℝ} {d : ℝ} (he : e ∈ s)
    (hle : ∀ i ∈ s, cost (lo i) (hi i) (w i) ≤ cost (lo i) (hi i) (g i))
    (hd : cost (lo e) (hi e) (w e) + d ≤ cost (lo e) (hi e) (g e)) :
    total s lo hi w + d ≤ total s lo hi g := by
  unfold total
  rw [← sum_erase_add _ _ he,← sum_erase_add _ (fun i => cost (lo i) (hi i) (g i)) he,
    add_assoc]
  exact add_le_add (sum_le_sum (fun i hi' => hle i (mem_erase.mp hi').2)) hd

private theorem repair_step (hF : G.Bal s (F-f)) (hbox : ∀ i ∈ s, lo i ≤ F i ∧ F i ≤ hi i)
    (hg : G.Bal s (g-f)) (he : e ∈ s) (hbad : ¬(lo e ≤ g e ∧ g e ≤ hi e)) :
    ∃ (w : E → ℝ) (d : ℝ), G.Bal s (w-f) ∧
      (∀ i ∈ s, |w i - g i| ≤ d) ∧ total s lo hi w + d ≤ total s lo hi g ∧
      score s lo hi F w < score s lo hi F g := by
  have hne : (F-g) e ≠ 0 := sub_ne_zero.mpr fun h => hbad (h ▸ hbox e he)
  obtain ⟨c,hc,hce,hrest⟩ := directed_cycle (sub_bal hF hg) he hne
  have hsign (i) (hi' : i ∈ s) (hci : c i ≠ 0) :
      c i = 1 ∧ g i < F i ∨ c i = -1 ∧ F i < g i := by
    simpa only [Pi.sub_apply,sub_pos,sub_neg] using (hrest i hi').resolve_left hci
  let J := s.filter (fun i => c i ≠ 0)
  let r (i) := radius (lo i) (hi i) (F i) (g i)
  have hJ : J.Nonempty := ⟨e,mem_filter.mpr ⟨he,hce⟩⟩
  obtain ⟨j,hj,hmin⟩ := exists_min_image J r hJ
  obtain ⟨hj,hcj⟩ := mem_filter.mp hj
  let d := r j
  let w (i) := g i + d*c i
  have hj' : F j ≠ g j :=
    (hsign j hj hcj).elim (fun h => h.2.ne') (fun h => h.2.ne)
  have hd : 0 < d := radius_pos _ _ hj'
  have hstep (i) (hi' : i ∈ s) (hci : c i ≠ 0) :
      Progress (lo i) (hi i) (F i) (g i) (w i) d :=
    progress (hbox i hi') (hsign i hi' hci) hd.le (hmin i (mem_filter.mpr ⟨hi',hci⟩))
  have hle (i) (hi' : i ∈ s) :
      cost (lo i) (hi i) (w i) ≤ cost (lo i) (hi i) (g i) ∧
      level (lo i) (hi i) (F i) (w i) ≤ level (lo i) (hi i) (F i) (g i) := by
    by_cases hci : c i = 0
    · simp [w,hci]
    exact ⟨(hstep i hi' hci).1,(hstep i hi' hci).2.1⟩
  refine ⟨w,d,step_bal hg hc d,?_,?_,?_⟩
  · intro i hi'
    unfold w
    rw [add_sub_cancel_left,abs_mul,abs_of_pos hd]
    rcases hrest i hi' with h|⟨h,_⟩|⟨h,_⟩ <;> simp [h,hd.le]
  · have hb := (hbox e he).1.trans (hbox e he).2
    exact decrease he (fun i hi' => (hle i hi').1)
      ((hstep e he hce).2.2.1 (bad_positive hb hbad))
  exact sum_lt_sum (fun i hi' => (hle i hi').2) ⟨j,hj,(hstep j hj hcj).2.2.2 rfl⟩

/-- Repair with a uniform error bound, without any integrality or
smallness hypothesis once one feasible target is given. -/
theorem repair (hF : G.Bal s (F-f)) (hbox : ∀ i ∈ s, lo i ≤ F i ∧ F i ≤ hi i)
    (hg : G.Bal s (g-f)) :
    ∃ w : E → ℝ, G.Bal s (w-f) ∧ (∀ i ∈ s, lo i ≤ w i ∧ w i ≤ hi i) ∧
      (∀ i ∈ s, |w i - g i| ≤ total s lo hi g) ∧ ∀ i ∉ s, w i = g i := by
  let P (n : ℕ) := ∃ w : E → ℝ, G.Bal s (w-f) ∧
    (∀ i ∈ s, |w i - g i| + total s lo hi w ≤ total s lo hi g) ∧
      score s lo hi F w = n
  have h : ∃ n, P n := ⟨_,g,hg,by simp,rfl⟩
  obtain ⟨w,hw,hle,hscore⟩ := Nat.find_spec h
  have hin (e) (he : e ∈ s) : lo e ≤ w e ∧ w e ≤ hi e := by
    by_contra hbad
    obtain ⟨v,d,hv,hvd,hd,hc⟩ := repair_step hF hbox hw he hbad
    refine Nat.find_min h (hc.trans_eq hscore) ⟨v,hv,?_,rfl⟩
    intro i hi'
    linarith [abs_sub_le (v i) (w i) (g i),hle i hi',hvd i hi']
  let y (i) := if i ∈ s then w i else g i
  have heq (i) (hi' : i ∈ s) : y i = w i := ite_eq_left hi'
  refine ⟨y,?_,fun i hi' => by rw [heq i hi']; exact hin i hi',?_,fun i hi' => ite_eq_right hi'⟩
  · intro p
    refine Eq.trans (sum_congr rfl ?_) (hw p)
    intro i hi'
    simp only [Pi.sub_apply,heq i hi']
  intro i hi'
  rw [heq i hi']
  exact (le_add_of_nonneg_right (total_nonneg ..)).trans (hle i hi')

end Rounding.Graph.Routing
