module

public import Poly.HexStripCuts

@[expose] public section

/-! Linear tests of the lifted coordinates along a section. A test
changes by one of a prescribed additive group of lengths at each
crossing. In particular, tests on a perpendicular coordinate and on
the signed sum of the two neighboring coordinates give lattice data. -/

noncomputable section
namespace Poly.HexStrip.Rows
open Set Hepta

variable {n k m : ℕ} [NeZero n] (R : Rows n k m)

def score (c : Fin n → ℝ) (z : ℂ) : ℝ := ∑ j, c j * R.T.lift R.hn z j

theorem score_u (c : Fin n → ℝ) (s : Fin k) (l : Fin m) :
    R.score c (R.T.p (s,l) + R.T.u (s,l)) =
      R.score c (R.T.p (s,l)) + c (R.axis s) * R.A.a (s,l) := by
  simp [score,Paving.lift,Paving.Coord.fst,R.A.delta_u R.hn,R.hu,
    mul_add,Finset.sum_add_distrib,mul_ite]

theorem score_v (c : Fin n → ℝ) (s : Fin k) (l : Fin m) :
    R.score c (R.T.p (s,l) + R.T.v (s,l)) =
      R.score c (R.T.p (s,l)) + c (R.A.V (s,l)) * R.A.b (s,l) := by
  simp [score,Paving.lift,Paving.Coord.snd,R.A.delta_v R.hn,
    mul_add,Finset.sum_add_distrib,mul_ite]

theorem score_both (c : Fin n → ℝ) (s : Fin k) (l : Fin m) :
    R.score c (R.T.p (s,l) + R.T.u (s,l) + R.T.v (s,l)) =
      R.score c (R.T.p (s,l)) + c (R.axis s) * R.A.a (s,l) +
      c (R.A.V (s,l)) * R.A.b (s,l) := by
  simp [score,Paving.lift,Paving.Coord.both,R.A.delta_u R.hn,R.A.delta_v R.hn,R.hu,
    mul_add,Finset.sum_add_distrib,mul_ite]

theorem score_run (c : Fin n → ℝ) (s : Fin k) :
    R.score c (R.tipEnd s) - R.score c (R.base s) = ∑ j, c j * R.run s j := by
  simp only [score,← Finset.sum_sub_distrib,run,mul_sub,start,finish,Paving.lift,base,tipEnd]

theorem linear_section (i : Fin n) (c : Fin n → ℝ) (G : AddSubgroup ℝ)
    (hi : c i = 0) (hc : ∀ j, c j ∈ G) (hw : ∀ j, c j * R.w ∈ G)
    (hs : ∀ s, i = R.axis s → ∑ j, c j * R.run s j ∈ G) :
    R.Section i (fun z => R.score c z ∈ G) := by
  constructor
  · intro l hl
    simp only [score,Paving.lift,Paving.Coord.vertex _ R.hn l hl,
      Paving.Coord.opposite _ R.hn l hl]
    constructor <;> apply G.sum_mem <;> intro j _ <;>
      split <;> simp only [mul_one,mul_zero,hc,G.zero_mem]
  · intro s e
    have ht : R.score c (R.tipEnd s) - R.score c (R.base s) ∈ G := by
      rw [score_run]; exact hs s e
    have hb : R.score c (R.base s + R.sweep s) = R.score c (R.base s) := by
      rw [base,sweep,score_u,← e,hi,zero_mul,add_zero]
    have he : R.score c (R.tipEnd s + R.sweep s) = R.score c (R.tipEnd s) := by
      rw [tipEnd,sweep,← R.same s R.last R.first,add_right_comm,score_both,
        score_v,← e,hi,zero_mul,add_zero]
    have h : R.score c (R.tipEnd s) ∈ G ↔ R.score c (R.base s) ∈ G := by
      simpa only [sub_add_cancel] using G.add_mem_cancel_left (y := R.score c (R.base s)) ht
    simp only [Stable,hb,he,h,and_self]
  · intro s l e
    have hv : c (R.axis s) * R.A.a (s,l) ∈ G := by
      have hh := hw (R.axis s)
      rw [← R.width (s,l)] at hh
      rcases le_total 0 (R.A.a (s,l)) with ha|ha
      · rwa [abs_of_nonneg ha] at hh
      · rwa [abs_of_nonpos ha,mul_neg,G.neg_mem_iff] at hh
    unfold Stable
    simp only [score_u,score_v,score_both,← e,hi,zero_mul,add_zero,G.add_mem_cancel_right hv,
      and_self]

def σ (i j : Fin n) : ℝ := polarity (height (edge i) (edge j))

theorem polarity_sq (x : ℝ) : polarity x * polarity x = 1 := by
  unfold polarity; split <;> simp

theorem signed_run (s : Fin k) :
    ∃ e : ℝ, (e = 1 ∨ e = -1) ∧ ∀ j, σ (R.axis s) j * R.run s j = e * R.amount s j := by
  let e := polarity (height (R.sweep s) (R.T.v (s,R.first))) * polarity (R.A.a (s,R.first))
  refine ⟨e,by unfold e polarity; split_ifs <;> norm_num,?_⟩
  intro j
  have ht := R.telescope s j id
  simp only [id_eq] at ht
  rw [run,← ht,amount,Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l _
  rw [Paving.Coord.snd,R.A.delta_v R.hn,add_sub_cancel_left]
  by_cases h : j = R.A.V (s,l)
  · rw [ite_eq_left h,ite_eq_left h.symm]
    have he : e = σ (R.axis s) j * polarity (R.A.b (s,l)) := by
      unfold e sweep
      rw [← R.same_polarity s l,R.A.u_eq,R.A.v_eq,
        polarity_height R.hn (R.A.distinct _) (R.A.ha _) (R.A.hb _),R.hu,← h,
        (R.A.equal_u R.hn (R.same s l R.first)).2,mul_right_comm,
        mul_assoc _ (polarity (R.A.a (s,R.first))) (polarity (R.A.a (s,R.first))),
        polarity_sq,mul_one]
      rfl
    have hid := inc_id 0 (R.A.b (s,l))
    simp only [inc,id_eq,zero_add,sub_zero,R.length] at hid
    rw [he,mul_assoc,← hid,← mul_assoc (polarity (R.A.b (s,l))),polarity_sq,one_mul]
  · rw [ite_eq_right h,ite_eq_right (Ne.symm h),mul_zero,mul_zero]
end Poly.HexStrip.Rows
