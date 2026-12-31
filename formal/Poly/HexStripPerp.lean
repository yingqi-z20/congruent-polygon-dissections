module

public import Poly.HexStripTrace
public import Poly.HexPlaneFloorCount

@[expose] public section

/-! Project onto a perpendicular pair of directions. In these two
coordinates each relevant strip contributes a single rectangle of
the same two side lengths, in either order. -/

noncomputable section
namespace Poly.HexStrip.Rows
open Set

variable {n k m : ℕ} [NeZero n] (R : Rows n k m)

def side (s : Fin k) (i : Fin n) : ℝ :=
  if i = R.axis s then R.A.a (s,R.first) else R.run s i

def lo (s : Fin k) (i : Fin n) : ℝ :=
  min (R.start s i) (R.start s i + R.side s i)

def hi (s : Fin k) (i : Fin n) : ℝ :=
  max (R.start s i) (R.start s i + R.side s i)

theorem size (s : Fin k) (i : Fin n) :
    R.hi s i - R.lo s i = if i = R.axis s then R.w else R.amount s i := by
  have e := inc_endpoints id (R.start s i) (R.side s i)
  rw [inc_id] at e
  simp only [id_eq] at e
  rw [hi,lo,← e,side]
  split
  · exact R.width _
  · exact R.run_abs _ _

abbrev Pair (i j : Fin n) := {s : Fin k // i = R.axis s ∨ j = R.axis s}

private theorem row_weight {i j : Fin n} (hij : i ≠ j) (F G : ℝ → ℝ) (s : Fin k) :
    (if i = R.axis s ∨ j = R.axis s then
      (F (R.hi s i) - F (R.lo s i)) * (G (R.hi s j) - G (R.lo s j)) else 0) =
      ∑ l, R.A.rect R.hn i j F G (s,l) := by
  simp only [hi,lo,← inc_endpoints,side,Paving.Axes.rect,R.hu]
  have ha (l) : R.A.a (s,l) = R.A.a (s,R.first) :=
    (R.A.equal_u R.hn (R.same s l R.first)).2
  by_cases hi : i = R.axis s
  · subst i
    rw [ite_eq_left (Or.inl rfl),ite_eq_left rfl,ite_eq_right hij.symm,← R.trace_eq,
      traceInc,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro l _
    simp [hij.symm,R.fixed,ha l,mul_ite]
  by_cases hj : j = R.axis s
  · subst j
    rw [ite_eq_left (Or.inr rfl),ite_eq_left rfl,ite_eq_right hi,← R.trace_eq,
      traceInc,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro l _
    simp [hi,R.fixed,ha l,ite_mul]
  · simp [hi,hj]

theorem sum_pair {i j : Fin n} (hij : i ≠ j) (F G : ℝ → ℝ) :
    (∑ s : R.Pair i j, (F (R.hi s i) - F (R.lo s i)) * (G (R.hi s j) - G (R.lo s j))) =
      (F 1 - F 0) * (G 1 - G 0) := by
  let p (s : Fin k) := i = R.axis s ∨ j = R.axis s
  have hp : ∀ s, s ∈ Finset.univ.filter p ↔ p s := by simp
  rw [← Finset.sum_subtype _ hp (fun s =>
    (F (R.hi s i) - F (R.lo s i)) * (G (R.hi s j) - G (R.lo s j))),Finset.sum_filter]
  have h := R.A.sum_rect R.hn i j F G
  rw [ite_eq_right hij,Fintype.sum_prod_type] at h
  exact (Finset.sum_congr rfl fun s _ => R.row_weight hij F G s).trans h

variable {r : Fin n}

theorem span_pos (hr : r ≠ 0) (hs : -r = r) : 0 < R.span r := by
  have h := R.perp_total hr hs
  have hk := R.hk
  have hw := R.wpos
  exact pos_of_mul_pos_right (h.trans_gt (Nat.cast_pos.mpr (NeZero.pos n))) (by positivity)

theorem perp_sides (hr : r ≠ 0) (hs : -r = r) (i : Fin n) (s : R.Pair i (i+r)) :
    R.hi s i - R.lo s i = (if i = R.axis s then R.w else R.span r) ∧
    R.hi s (i+r) - R.lo s (i+r) = (if i = R.axis s then R.span r else R.w) := by
  have hi : i ≠ i+r := by simpa using hr
  rw [R.size,R.size]
  rcases s.property with h|h
  · rw [ite_eq_left h,ite_eq_left h,ite_eq_left h,ite_eq_right (show i+r ≠ R.axis s by
      rwa [← h,ne_comm]),R.amount_eq,← h,add_sub_cancel_left,hs,ite_self]
    trivial
  · have h' : i ≠ R.axis s := by rwa [← h]
    rw [ite_eq_right h',ite_eq_right h',ite_eq_right h',ite_eq_left h,R.amount_eq,← h,
      show i-(i+r) = -r by abel,neg_neg,hs,ite_self]
    trivial

def perpendicular (hr : r ≠ 0) (hs : -r = r) (i : Fin n) :
    RectangleTiling (R.Pair i (i+r)) 1 :=
  RectangleTiling.of_weights one_pos
    (fun s => R.lo s i) (fun s => R.hi s i)
    (fun s => R.lo s (i+r)) (fun s => R.hi s (i+r))
    (fun s => by rw [← sub_pos,(R.perp_sides hr hs i s).1]; split <;>
      first | exact R.wpos | exact R.span_pos hr hs)
    (fun s => by rw [← sub_pos,(R.perp_sides hr hs i s).2]; split <;>
      first | exact R.wpos | exact R.span_pos hr hs)
    (R.sum_pair (by simpa using hr))

theorem span_integral (hr : r ≠ 0) (hs : -r = r) :
    ∃ q : ℕ, 0 < q ∧ 1 = q*R.span r := by
  apply (R.perpendicular hr hs 0).side_integral one_pos (R.span_pos hr hs)
  intro s
  change R.hi s 0 - R.lo s 0 = _ ∨ R.hi s (0+r) - R.lo s (0+r) = _
  rw [(R.perp_sides hr hs 0 s).1,(R.perp_sides hr hs 0 s).2]
  split <;> simp

private theorem card_pop (i j : Fin n) :
    (Finset.univ.filter (fun s : R.Pair i j => i = R.axis s)).card = R.pop i := by
  let p (s : Fin k) := i = R.axis s ∨ j = R.axis s
  have hp : ∀ s, s ∈ Finset.univ.filter p ↔ p s := by simp
  have h : (∑ s : R.Pair i j, if i = R.axis s then 1 else 0) = R.pop i := by
    rw [← Finset.sum_subtype _ hp (fun s => if i = R.axis s then (1:ℕ) else 0),Finset.sum_filter]
    have e : R.pop i = ∑ s, if R.axis s = i then 1 else 0 := by simp [pop]
    rw [e]
    apply Finset.sum_congr rfl
    intro s _
    by_cases hs : i = R.axis s
    · simp [hs]
    · simp [hs,eq_comm]
  simpa using h

theorem pop_dvd {p q : ℕ} (hr : r ≠ 0) (hs : -r = r)
    (hp : 0 < p) (hq : 0 < q) (hw : R.w = 1/(p:ℝ)) (hl : R.span r = 1/(q:ℝ)) (i : Fin n) :
    (p / Nat.gcd p q) * (q / Nat.gcd p q) ∣ R.pop i := by
  rw [← R.card_pop i (i+r)]
  apply (R.perpendicular hr hs i).count_dvd hp hq
  · intro s h
    change R.hi s i - R.lo s i = _ ∧ R.hi s (i+r) - R.lo s (i+r) = _
    simpa only [ite_eq_left h,hw,hl] using R.perp_sides hr hs i s
  · intro s h
    change R.hi s i - R.lo s i = _ ∧ R.hi s (i+r) - R.lo s (i+r) = _
    simpa only [ite_eq_right h,hw,hl] using R.perp_sides hr hs i s

end Poly.HexStrip.Rows
