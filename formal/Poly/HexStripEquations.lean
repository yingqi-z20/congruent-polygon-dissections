module

public import Poly.HexStripSquare

@[expose] public section

/-! Slice counts for rows of parallelograms swept by the same vector.
Each row parallel to the chosen direction contributes either the whole
length or zero. Other rows contribute one width per crossing tile. -/

noncomputable section
namespace Poly.HexStrip
open Hepta Set

variable {n k m : ℕ} {ι : Type*}

private theorem unit_count [Fintype ι] (f : ι → ℝ) (hf : ∀ i, f i = 0 ∨ f i = 1) :
    ∃ N : ℕ, ∑ i, f i = (N : ℝ) := by
  classical
  refine ⟨_,Eq.trans ?_ (Finset.sum_boole (R := ℝ) (fun i => f i = 1) Finset.univ)⟩
  apply Finset.sum_congr rfl
  intro i _
  rcases hf i with h|h <;> simp [h]

private theorem inc_cut {a : ℝ} (ha : a ≠ 0) (x u : ℝ) :
    inc (cut u) x a = if u ∈ Ico (min x (x+a)) (max x (x+a)) then 1 else 0 := by
  rw [inc_endpoints,cut_diff (min_lt_max.mpr (by simpa using ha))]

namespace Paving.Axes
variable {T : Paving (2*n) (Fin k × Fin m)} (A : T.Axes)

private def widthHit (hn : 3 ≤ n) (i : Fin n) (u : ℝ) (t : Fin k × Fin m) : ℝ :=
  if i = A.U t then inc (cut u) ((T.coord hn i).F (T.p t)) (A.a t) else 0

private def traceHit (hn : 3 ≤ n) (i : Fin n) (u : ℝ) (t : Fin k × Fin m) : ℝ :=
  if i = A.V t then inc (cut u) ((T.coord hn i).F (T.p t)) (A.b t) else 0

private theorem width_cases (hn : 3 ≤ n) (i : Fin n) (u : ℝ) (t : Fin k × Fin m) :
    A.widthHit hn i u t = 0 ∨ A.widthHit hn i u t = 1 := by
  rw [widthHit,inc_cut (A.ha _)]
  split_ifs <;> simp

private theorem trace_cases (hn : 3 ≤ n) (i : Fin n) (u : ℝ) (t : Fin k × Fin m) :
    A.traceHit hn i u t = 0 ∨ A.traceHit hn i u t = 1 := by
  rw [traceHit,inc_cut (A.hb _)]
  split_ifs <;> simp

private theorem width_constant (hn : 3 ≤ n) (hm : 0 < m)
    (hsame : ∀ s l r, T.u (s,l) = T.u (s,r))
    (hlink : ∀ s l (hl : l+1 < m), T.p (s,⟨l+1,hl⟩) =
      T.p (s,⟨l,by omega⟩) + T.v (s,⟨l,by omega⟩))
    (i : Fin n) (u : ℝ) (s : Fin k) (t : Fin m) :
    A.widthHit hn i u (s,t) = A.widthHit hn i u (s,⟨0,hm⟩) := by
  obtain ⟨l,hl⟩ := t
  induction l with
  | zero => rfl
  | succ l ih =>
    let t : Fin m := ⟨l,by omega⟩
    obtain ⟨hU,ha⟩ := A.equal_u hn (hsame s ⟨l+1,hl⟩ t)
    rw [← ih t.isLt,widthHit,widthHit,hU,ha,hlink s l hl, Coord.snd,A.delta_v hn]
    by_cases h : i = A.U (s,t)
    · have h' : i ≠ A.V (s,t) := h ▸ A.distinct (s,t)
      rw [ite_eq_right h',add_zero]
    · simp only [t] at hU ha h
      rw [ite_eq_right h,ite_eq_right h]

private theorem hit_exists (hn : 3 ≤ n) (t : Fin k × Fin m) :
    ∃ i : Fin n, ∃ u : ℝ, A.widthHit hn i u t = 1 := by
  let x := (T.coord hn (A.U t)).F (T.p t)
  refine ⟨A.U t,min x (x + A.a t),?_⟩
  rw [widthHit,ite_eq_left rfl,inc_cut (A.ha _),ite_eq_left]
  exact ⟨le_rfl, min_lt_max.mpr (show x ≠ x + A.a t by simpa using A.ha t)⟩

/-- Area equation, in units in which the outer side length is one. -/
theorem area_equation (hn : 3 ≤ n) {w : ℝ} {L : Fin m → ℝ}
    (ha : ∀ t, |A.a t| = w) (hb : ∀ t, |A.b t| = L t.2) :
    (k:ℝ) * w * (∑ l, L l) = (n.choose 2 : ℝ) := by
  have h := A.area hn
  simp only [Fintype.sum_prod_type,ha,hb,← Finset.mul_sum,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at h
  rwa [mul_assoc,mul_left_comm]

/-- Slice equation, in side units. N counts complete rows and M counts
individual tiles whose trace is in the chosen direction. -/
theorem slice_equation (hn : 3 ≤ n) (hk : 0 < k) (hm : 0 < m)
    (hsame : ∀ s l r, T.u (s,l) = T.u (s,r))
    (hlink : ∀ s l (hl : l+1 < m), T.p (s,⟨l+1,hl⟩) =
      T.p (s,⟨l,by omega⟩) + T.v (s,⟨l,by omega⟩))
    {w : ℝ} {L : Fin m → ℝ} (hw : 0 < w) (hL : 0 < ∑ l, L l)
    (ha : ∀ t, |A.a t| = w) (hb : ∀ t, |A.b t| = L t.2) :
    ∃ N M : ℕ, 0 < N ∧ (N:ℝ) * (∑ l, L l) + (M:ℝ) * w = (n:ℝ) - 1 := by
  let s₀ : Fin k := ⟨0,hk⟩
  let l₀ : Fin m := ⟨0,hm⟩
  obtain ⟨i,u,hui⟩ := A.hit_exists hn (s₀,l₀)
  let C (s : Fin k) := A.widthHit hn i u (s,l₀)
  let D := A.traceHit hn i u
  have hc (s : Fin k) : C s = 0 ∨ C s = 1 := A.width_cases hn i u _
  obtain ⟨N,hN⟩ := unit_count C hc
  obtain ⟨M,hM⟩ := unit_count D (A.trace_cases hn i u)
  have hN' : 0 < (N:ℝ) := by
    rw [← hN]
    apply Finset.sum_pos' _ ⟨s₀,Finset.mem_univ _,one_pos.trans_eq hui.symm⟩
    intro s _
    rcases hc s with h|h <;> simp [h]
  have h (t : Fin k × Fin m) :
      A.slice hn i (cut u) t = C t.1 * L t.2 + D t * w := by
    have he : A.widthHit hn i u t = C t.1 := A.width_constant hn hm hsame hlink i u t.1 t.2
    rw [← he,slice,ha,hb,widthHit]
    simp only [D,traceHit,ite_mul,zero_mul]
  have e : (N:ℝ) * (∑ l, L l) + (M:ℝ) * w = ((n:ℝ)-1) * (cut u 1 - cut u 0) := by
    rw [← A.sum_slice hn i (cut u),← hN,← hM]
    simp_rw [h]
    rw [Finset.sum_add_distrib,← Finset.sum_mul,Fintype.sum_prod_type,Finset.sum_mul]
    simp only [Finset.mul_sum,Fintype.sum_prod_type]
  refine ⟨N,M,Nat.cast_pos.mp hN',?_⟩
  have hpos := add_pos_of_pos_of_nonneg (mul_pos hN' hL)
    (mul_nonneg (Nat.cast_nonneg (α := ℝ) M) hw.le)
  rw [cut_diff one_pos] at e
  split at e
  · rwa [mul_one] at e
  · rw [mul_zero] at e
    exact (hpos.ne' e).elim

end Paving.Axes
end Poly.HexStrip
