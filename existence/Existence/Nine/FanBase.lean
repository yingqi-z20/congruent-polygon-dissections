module

public import Existence.Nine.Defs
public import Poly.WindingBalance

/-! The orientation, edge direction and fan identities behind both
certificates. A positive fan is used with multiplicity, so no convexity
or simplicity assumption about the stored chambers is required. -/

@[expose] public section
noncomputable section

namespace Existence.Nine.Fan
open Poly.Winding Complex DihedralGroup Table

theorem allBelow_spec {p : ℕ → Bool} {n : ℕ} (h : allBelow p n = true) {i : ℕ}
    (hi : i < n) : p i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [allBelow, Bool.and_eq_true] at h
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi|rfl
    · exact ih h.1 hi
    · exact h.2

theorem shape_spec {x : ℕ} (hx : shapeOK x = true) :
    3 ≤ wM x ∧ wM x ≤ 8 ∧ (∀ k < wM x, edgeOK x k = true) ∧
    ∀ k < wM x - 2, fanOK x (k+1) = true := by
  simp only [shapeOK, Bool.and_eq_true, Nat.ble_eq] at hx
  refine ⟨hx.1.1.1, hx.1.1.2, fun _ hk => allBelow_spec hx.1.2 hk, ?_⟩
  intro k hk
  simpa using allBelow_spec hx.2 (show k + 1 < wM x - 1 by omega)

/-- The involution test recognizes real and purely imaginary differences. -/
private theorem direction {e : Bool} {d : ℂ}
    (h : (starRingEnd ℂ) d = (bif e then -d else d)) :
    ∃ t : ℝ, d = (t : ℂ) * (if e then I else 1) := by
  cases e
  · have hi := congrArg Complex.im h
    simp only [conj_im, Bool.cond_false] at hi
    exact ⟨d.re, Complex.ext (by simp) (by simp; linarith)⟩
  · have hr := congrArg Complex.re h
    simp only [conj_re, neg_re, Bool.cond_true] at hr
    exact ⟨d.im, Complex.ext (by simp; linarith) (by simp)⟩

/-- An edge whose rotated difference passed the direction test gives
exactly the two recorded endpoint terms, even after translation. -/
theorem endpoints (a b tr : Z6) (e : Bool) (i : ℕ)
    (h : let d := unrot i (b.sub a)
         (bif e then Z6.beq d.bar d.neg else Z6.beq d.bar d) = true)
    (y : ℂ) :
    Gf e ((unrot i (a.add tr)).eval / 18) y -
        Gf e ((unrot i (b.add tr)).eval / 18) y =
      ∑ m : H, sgn m * edge y (gf m (a.eval / 18 + tr.eval / 18))
        (gf m (b.eval / 18 + tr.eval / 18)) := by
  let j : ZMod 9 := -((9 - i : ℕ) : ZMod 9)
  have hr (x : Z6) : (unrot i x).eval = U ^ (-j).val * x.eval := by
    simp only [j, neg_neg, ZMod.val_natCast, unrot, Z6.eval_rot]
    rfl
  have hb : (starRingEnd ℂ) (unrot i (b.sub a)).eval =
      (bif e then -(unrot i (b.sub a)).eval else (unrot i (b.sub a)).eval) := by
    cases e
    · simpa only [Z6.eval_bar, Bool.cond_false] using Z6.eval_of_beq
        (show Z6.beq (unrot i (b.sub a)).bar (unrot i (b.sub a)) = true from h)
    · simpa only [Z6.eval_bar, Z6.eval_neg, Bool.cond_true] using Z6.eval_of_beq
        (show Z6.beq (unrot i (b.sub a)).bar (unrot i (b.sub a)).neg = true from h)
  obtain ⟨t,ht⟩ := direction hb
  rw [hr, Z6.eval_sub] at ht
  have hp : b.eval / 18 + tr.eval / 18 - (a.eval / 18 + tr.eval / 18) =
      ((t / 18 : ℝ) : ℂ) * dirv e j.val := by
    have hm := congrArg (fun z => U ^ j.val * z) ht
    rw [← mul_assoc, ← U_pow_val_add, add_neg_cancel, ZMod.val_zero, pow_zero, one_mul] at hm
    rw [add_sub_add_right_eq_sub, ← sub_div, hm, dirv]
    push_cast
    ring
  rw [sym_edge e j _ _ (t/18) hp, hr, hr, Z6.eval_add, Z6.eval_add]
  simp only [mul_add, add_div, mul_div_assoc]

theorem fold (y : ℂ) (p : ℕ → ℂ) (m : ℕ) (hm : 2 ≤ m) :
    (∑ k ∈ Finset.range m, edge y (p (endIdx m k 0)) (p k)) =
      ∑ k ∈ Finset.range (m - 2),
        (edge y (p 0) (p (k+1)) + edge y (p (k+1)) (p (k+2)) +
          edge y (p (k+2)) (p 0)) := by
  have he : (∑ k ∈ Finset.range m, edge y (p (endIdx m k 0)) (p k)) =
      edge y (p (m-1)) (p 0) + ∑ k ∈ Finset.range (m-1), edge y (p k) (p (k+1)) := by
    nth_rw 1 [show m = (m-1)+1 by omega]
    rw [Finset.sum_range_succ', add_comm]
    rfl
  rw [he]
  clear he
  induction m, hm using Nat.le_induction with
  | base => simp [edge_rev y (p 1) (p 0)]
  | succ m hm ih =>
    rw [show m+1-1 = m-1+1 by omega, show m+1-2 = m-2+1 by omega,
      Finset.sum_range_succ, Finset.sum_range_succ, ← ih, show m-2+1 = m-1 by omega,
      show m-2+2 = m-1+1 by omega, edge_rev y (p 0) (p (m-1))]
    abel

/-- Translate, then apply one of the dihedral motions, with its sign.
Only triangle interiors away from the exceptional lines are tested. -/
theorem move_tri (m : H) (u y a b c : ℂ) :
    y ∈ tri (gf m (a+u)) (gf m (b+u)) (gf m (c+u)) ↔ gf m⁻¹ y - u ∈ tri a b c := by
  let L := (gL m).toLinearEquiv.toLinearMap
  let f := L.toAffineMap.comp (AffineEquiv.constVAdd ℝ ℂ u).toAffineMap
  have hf (z : ℂ) : f z = gf m (z+u) := by
    change gL m (u+z) = _
    rw [gL_apply, add_comm]
  have he : f '' tri a b c = tri (gf m (a+u)) (gf m (b+u)) (gf m (c+u)) := by
    rw [tri,AffineMap.image_convexHull,Set.image_insert_eq,Set.image_insert_eq,Set.image_singleton,
      hf,hf,hf,tri]
  rw [← he, Set.mem_image]
  constructor
  · rintro ⟨z,hz,rfl⟩
    rwa [hf,gf_inv,add_sub_cancel_right]
  · exact fun h => ⟨_,h,by rw [hf,sub_add_cancel,gf_inv']⟩

theorem edge_signed (m : H) (y a b c : ℂ)
    (hp : 0 < (sgn m : ℝ) * det (b-a) (c-a))
    (h1 : 0 < det (b-a) (c-a) → Good y a b c)
    (h2 : 0 < det (c-a) (b-a) → Good y a c b) :
    sgn m * (edge y a b + edge y b c + edge y c a) = ind (tri a b c) y := by
  cases m with
  | r i =>
    simp only [sgn,Int.cast_one,one_mul] at hp ⊢
    exact triangle hp (h1 hp)
  | sr i =>
    simp only [sgn,Int.cast_neg,Int.cast_one,neg_one_mul] at hp ⊢
    have hp' : 0 < det (c-a) (b-a) := by
      rw [show det (c-a) (b-a) = -det (b-a) (c-a) by unfold det; ring]
      exact hp
    have htri : tri a b c = tri a c b := by rw [tri,tri,show ({a,b,c} : Set ℂ) = {a,c,b} by ext; simp; tauto]
    rw [htri,edge_rev y a b,edge_rev y b c,edge_rev y c a]
    classical
    change _ = (if y ∈ tri a c b then (1 : ℤ) else 0)
    rw [← triangle hp' (h2 hp')]
    abel

theorem edges_fold {x : ℕ} (h : shapeOK x = true) (tr : Z6) (y : ℂ) :
    edges x tr y = ∑ m : H, sgn m *
      (∑ k ∈ Finset.range (wM x - 2),
        let p := fun i => gf m (point x i + tr.eval / 18)
        edge y (p 0) (p (k+1)) + edge y (p (k+1)) (p (k+2)) +
          edge y (p (k+2)) (p 0)) := by
  have hs := shape_spec h
  let p := fun m i => gf m (point x i + tr.eval / 18)
  have he (k) (hk : k ∈ Finset.range (wM x)) :
      ep x k 0 tr y - ep x k 1 tr y =
        ∑ m : H, sgn m * edge y (p m (endIdx (wM x) k 0)) (p m k) :=
    endpoints _ (wV x k) tr (Nat.blt 15 (wCls x k)) (Nat.land (wCls x k) 15)
      (hs.2.2.1 k (Finset.mem_range.mp hk)) y
  rw [edges,Finset.sum_congr rfl he,Finset.sum_comm]
  exact Finset.sum_congr rfl fun m _ => by
    rw [← Finset.mul_sum,fold y (p m) (wM x) (by omega)]

theorem half_plane (a b c z t r : ℂ) (q : ℝ) (hz : z ∈ tri a b c)
    (ha : (r * (a+t)).re ≤ q) (hb : (r * (b+t)).re ≤ q) (hc : (r * (c+t)).re ≤ q) :
    (r * (z+t)).re ≤ q := by
  let S := {x : ℂ | (r * (x+t)).re ≤ q}
  have hs : ({a,b,c} : Set ℂ) ⊆ S := by
    simp only [Set.insert_subset_iff, Set.singleton_subset_iff]
    exact ⟨ha,hb,hc⟩
  have hv : Convex ℝ S := by
    intro x hx y hy s u hp hu he
    have heq : (r * (s • x + u • y + t)).re =
        s * (r * (x+t)).re + u * (r * (y+t)).re := by
      simp only [mul_re,add_re,add_im,smul_re,smul_im,smul_eq_mul]
      linear_combination (r.im * t.im - r.re * t.re) * he
    change (r * (_ + t)).re ≤ q
    rw [heq]
    exact (add_le_add (mul_le_mul_of_nonneg_left hx hp)
      (mul_le_mul_of_nonneg_left hy hu)).trans (by rw [← add_mul, he, one_mul])
  exact convexHull_min hs hv hz

end Existence.Nine.Fan
