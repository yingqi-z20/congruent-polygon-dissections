module

public import Poly.HexStripCounts

@[expose] public section

/-! Consecutive parallelograms share the entire swept edge. Disjoint
interiors force their traces to move strictly to the same side of the
sweep axis. This gives a single projected trace interval, with no loss
to backtracking, for every other direction. -/

noncomputable section
namespace Poly.HexStrip
open Set Hepta Filter Topology

private theorem same_side {p u v w : ℂ} (hu : u ≠ 0) (hv : height u v ≠ 0)
    (hw : height u w ≠ 0) (hs : 0 < height u w / height u v) :
    ¬ Disjoint (interior (para p u v)) (interior (para p u w)) := by
  let b := height u w / height u v
  have e : height u w = height u (b • v) := by
    rw [map_smul,smul_eq_mul,show b * height u v = _ from div_mul_cancel₀ _ hv]
  obtain ⟨a,ha⟩ := (height_eq hu).mp e
  have h₁ : ∀ᶠ t : ℝ in 𝓝 0, 1/2+t*a ∈ Ioo (0:ℝ) 1 :=
    (show ContinuousAt (fun t : ℝ => 1/2+t*a) 0 by fun_prop).eventually
      (isOpen_Ioo.eventually_mem (by norm_num))
  have h₂ : ∀ᶠ t : ℝ in 𝓝 0, t*b < 1 :=
    (show ContinuousAt (fun t : ℝ => t*b) 0 by fun_prop).eventually_lt
      continuousAt_const (by simp)
  have h₃ : ∀ᶠ t : ℝ in 𝓝[>] 0, t ∈ Ioi (0:ℝ) := eventually_mem_nhdsWithin
  have h₄ : ∀ᶠ t : ℝ in 𝓝 0, t < 1 := isOpen_Iio.eventually_mem (show (0:ℝ) ∈ Iio 1 by norm_num)
  obtain ⟨t,ht,hA,hB,hC⟩ :=
    (h₃.and ((h₁.and (h₂.and h₄)).filter_mono nhdsWithin_le_nhds)).exists
  rw [para_interior p hu hv,para_interior p hu hw,Set.disjoint_left]
  intro h
  apply h (a := p + (1/2 : ℝ) • u + t • w)
  · refine ⟨(1/2+t*a,t*b),⟨hA,⟨mul_pos ht hs,hB⟩⟩,?_⟩
    rw [paraMap_apply,ha]
    simp only [add_smul,mul_smul,smul_add]
    abel
  · exact ⟨(1/2,t),⟨by norm_num,⟨ht,hC⟩⟩,paraMap_apply ..⟩

private theorem next_polarity {p u v w : ℂ} (hu : u ≠ 0) (hv : height u v ≠ 0)
    (hw : height u w ≠ 0)
    (hd : Disjoint (interior (para p u v)) (interior (para (p+v) u w))) :
    polarity (height u w) = polarity (height u v) := by
  rw [para_reverse p u v] at hd
  have h : ¬ 0 < height u w / height u (-v) :=
    fun hs => same_side hu (by rwa [map_neg,neg_ne_zero]) hw hs hd
  rw [map_neg] at h
  unfold polarity
  rcases lt_or_gt_of_ne hv with hv|hv <;> rcases lt_or_gt_of_ne hw with hw|hw
  · rw [ite_eq_right hw.not_gt,ite_eq_right hv.not_gt]
  · exact (h (div_pos hw (neg_pos.mpr hv))).elim
  · exact (h (div_pos_of_neg_of_neg hw (neg_neg_of_pos hv))).elim
  · rw [ite_eq_left hw,ite_eq_left hv]

namespace Rows
variable {n k m : ℕ} [NeZero n] (R : Rows n k m)

def first : Fin m := ⟨0,R.hm⟩

theorem same_polarity (s : Fin k) (l : Fin m) :
    polarity (height (R.T.u (s,l)) (R.T.v (s,l))) =
      polarity (height (R.T.u (s,R.first)) (R.T.v (s,R.first))) := by
  obtain ⟨l,hl⟩ := l
  induction l with
  | zero => rfl
  | succ l ih =>
    let t : Fin m := ⟨l,by omega⟩
    let r : Fin m := ⟨l+1,hl⟩
    have hne : (s,t) ≠ (s,r) := by simp [t,r]
    have hd := R.T.tiling.apart hne
    dsimp only at hd
    have hw := R.T.hv (s,r)
    rw [R.same s r t] at hw hd
    rw [show R.T.p (s,r) = R.T.p (s,t) + R.T.v (s,t) from R.link s l hl] at hd
    rw [← ih t.isLt,R.same s r t]
    exact next_polarity (R.T.hu _) (R.T.hv _) hw hd

private theorem common_sign (s : Fin k) (j : Fin n) :
    ∃ e : ℝ, (e = 1 ∨ e = -1) ∧
      ∀ l, R.A.V (s,l) = j → polarity (R.A.b (s,l)) = e := by
  by_cases h : ∃ l, R.A.V (s,l) = j
  · obtain ⟨r,hr⟩ := h
    refine ⟨polarity (R.A.b (s,r)),by unfold polarity; split <;> simp,?_⟩
    intro l hl
    have e := (R.same_polarity s l).trans (R.same_polarity s r).symm
    rw [R.A.u_eq,R.A.v_eq,R.A.u_eq (s,r),R.A.v_eq (s,r),
      polarity_height R.hn (R.A.distinct _) (R.A.ha _) (R.A.hb _),
      polarity_height R.hn (R.A.distinct _) (R.A.ha _) (R.A.hb _),
      R.hu,R.hu,hl,hr,(R.A.equal_u R.hn (R.same s l r)).2] at e
    exact mul_left_cancel₀ (mul_ne_zero (polarity_ne _) (polarity_ne _)) e
  · exact ⟨1,Or.inl rfl,fun l hl => (h ⟨l,hl⟩).elim⟩

def last : Fin m := ⟨m-1,by have := R.hm; omega⟩

def start (s : Fin k) (i : Fin n) : ℝ :=
  (R.T.coord R.hn i).F (R.T.p (s,R.first))

def finish (s : Fin k) (i : Fin n) : ℝ :=
  (R.T.coord R.hn i).F (R.T.p (s,R.last) + R.T.v (s,R.last))

def run (s : Fin k) (i : Fin n) : ℝ := R.finish s i - R.start s i

theorem fixed (s : Fin k) (l : Fin m) :
    (R.T.coord R.hn (R.axis s)).F (R.T.p (s,l)) = R.start s (R.axis s) := by
  obtain ⟨l,hl⟩ := l
  induction l with
  | zero => rfl
  | succ l ih =>
    let t : Fin m := ⟨l,by omega⟩
    have h : R.axis s ≠ R.A.V (s,t) := by rw [← R.hu s t]; exact R.A.distinct _
    rw [R.link s l hl,Paving.Coord.snd,R.A.delta_v R.hn,ite_eq_right h,add_zero,ih]

def traceInc (s : Fin k) (j : Fin n) (G : ℝ → ℝ) : ℝ :=
  ∑ l, if j = R.A.V (s,l) then
    inc G ((R.T.coord R.hn j).F (R.T.p (s,l))) (R.A.b (s,l)) else 0

theorem trace_id (s : Fin k) (j : Fin n) : R.traceInc s j id = R.amount s j := by
  simp only [traceInc,amount,inc_id,R.length,eq_comm]

theorem telescope (s : Fin k) (j : Fin n) (G : ℝ → ℝ) :
    ∑ l, (G ((R.T.coord R.hn j).F (R.T.p (s,l) + R.T.v (s,l))) -
      G ((R.T.coord R.hn j).F (R.T.p (s,l)))) = G (R.finish s j) - G (R.start s j) := by
  let g (l : ℕ) := if hl : l < m then G ((R.T.coord R.hn j).F (R.T.p (s,⟨l,hl⟩)))
    else G (R.finish s j)
  have hg : g 0 = G (R.start s j) := by simp only [g,dite_eq_left R.hm]; rfl
  have hg' : g m = G (R.finish s j) := by simp [g]
  rw [← hg,← hg',← Finset.sum_range_sub,← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro l _
  simp only [g,dite_eq_left l.isLt]
  by_cases hl : l.val+1 < m
  · rw [dite_eq_left hl,R.link s l.val hl]
  · have h : l = R.last := Fin.ext (by simp only [last]; omega)
    rw [dite_eq_right hl,h,finish]

private theorem oriented_inc (s : Fin k) (j : Fin n) :
    ∃ e : ℝ, (e = 1 ∨ e = -1) ∧ ∀ G, R.traceInc s j G =
      e * (G (R.finish s j) - G (R.start s j)) := by
  obtain ⟨e,he,hs⟩ := R.common_sign s j
  refine ⟨e,he,fun G => ?_⟩
  rw [traceInc,← R.telescope s j G,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l _
  rw [Paving.Coord.snd,R.A.delta_v R.hn]
  by_cases h : j = R.A.V (s,l)
  · rw [ite_eq_left h,ite_eq_left h,inc,hs _ h.symm]
  · rw [ite_eq_right h,ite_eq_right h,add_zero,sub_self,mul_zero]

theorem amount_nonneg (s : Fin k) (j : Fin n) : 0 ≤ R.amount s j := by
  apply Finset.sum_nonneg
  intro l _
  split
  · exact (R.lpos l).le
  · exact le_rfl

theorem run_abs (s : Fin k) (j : Fin n) : |R.run s j| = R.amount s j := by
  obtain ⟨e,he,h⟩ := R.oriented_inc s j
  have h' : R.amount s j = e * R.run s j := (R.trace_id s j).symm.trans (h id)
  have he' : |e| = 1 := by rcases he with rfl|rfl <;> simp
  rw [← abs_of_nonneg (R.amount_nonneg s j),h',abs_mul,he',one_mul]

theorem trace_eq (s : Fin k) (j : Fin n) (G : ℝ → ℝ) :
    R.traceInc s j G = inc G (R.start s j) (R.run s j) := by
  obtain ⟨e,_,h⟩ := R.oriented_inc s j
  have h' : e * R.run s j = polarity (R.run s j) * R.run s j := by
    have he : R.amount s j = e * R.run s j := (R.trace_id s j).symm.trans (h id)
    have hid := inc_id 0 (R.run s j)
    rw [inc,id_eq,id_eq,zero_add,sub_zero,R.run_abs] at hid
    exact he.symm.trans hid.symm
  by_cases hr : R.run s j = 0
  · have hf := sub_eq_zero.mp hr
    rw [h,hr,hf,inc,add_zero,sub_self,mul_zero,mul_zero]
  · rw [h,mul_right_cancel₀ hr h',inc,run,add_sub_cancel]

end Rows
end Poly.HexStrip
