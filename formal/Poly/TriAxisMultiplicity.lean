module

public import Poly.TriAxisEliminate

@[expose] public section

/-! The derivative identity determines multiplicities at every height.
A width bound at each starting height replaces the slope and primitive
polynomial arguments. Integrality of the copy counts then leaves no
possible jump in the first half of the prototype, and reflection deals
with the second half. -/
noncomputable section
namespace Poly.TriAxis
open AddMonoidAlgebra

theorem coeff_one (x : ℝ) : (1 : Series).coeff x = if x = 0 then 1 else 0 :=
  Finsupp.single_apply

theorem deriv_C (x : ℝ) : deriv (C x) = 0 := by
  change deriv (single 0 x) = 0
  rw [deriv_single]
  simp

namespace Data
variable {k : ℕ} (w : Data k)

private theorem divide : w.F ∣ w.B + deriv w.F := by
  have h := congrArg deriv w.FL
  rw [deriv_mul,deriv_sub,deriv_one,deriv_Y,map_one,one_mul,zero_sub] at h
  have hg : w.L * (w.B + deriv w.F) = w.F*(w.L - C w.rate*w.J - deriv w.L) := by
    linear_combination w.bezout + h - w.FL
  refine ⟨w.B*(w.L - C w.rate*w.J - deriv w.L) + C w.rate*w.J*(w.B + deriv w.F),?_⟩
  linear_combination w.B * hg - (w.B + deriv w.F) * w.bezout

theorem multB : w.B + deriv w.F = C w.d * w.F := by
  obtain ⟨G,hg⟩ := w.divide
  have h := w.rangeF.constant (w.F_lo.trans_ne w.base_pos.ne')
    (w.F_hi.trans_ne w.base_pos.ne') (Q := G)
    (by rw [← hg]; exact w.rangeB.add w.rangeF.deriv)
  rw [h,mul_comm] at hg
  have hh := congrArg (fun P : Series => P.coeff w.d) hg
  simp only [coeff_add,add_apply,coeff_deriv,w.no_apex,w.F_hi,zero_add,coeff_C_mul] at hh
  rw [hg,mul_right_cancel₀ w.base_pos.ne' hh]

theorem height_count : w.H * w.c = w.s := by
  have h := congrArg (fun P : Series => P.coeff 0) w.multB
  simp only [coeff_add,add_apply,coeff_deriv,zero_mul,add_zero,coeff_C_mul,w.F_lo] at h
  have he := w.F_start
  rw [w.F_lo,h] at he
  linear_combination w.c * w.height + he

theorem rate_eq : w.rate = w.H := (div_eq_iff w.base_pos.ne').mpr w.height_count.symm

theorem multA : w.A + deriv w.F = w.F := by
  have h := w.difference
  rw [w.rate_eq] at h
  have he : C w.d + C w.H = 1 := by rw [← map_add,w.height,map_one]
  linear_combination h + w.multB + w.F * he

theorem countA (x : ℝ) : w.A.coeff x = (1-x) * w.F.coeff x := by
  have h := congrArg (fun P : Series => P.coeff x) w.multA
  simp only [coeff_add,add_apply,coeff_deriv] at h
  linarith

theorem intF (x : ℝ) : ∃ n : ℕ, w.F.coeff x = n := by
  obtain ⟨m,hm⟩ := w.intA (w.d-x)
  obtain ⟨n,hn⟩ := w.intB x
  exact ⟨m+n, by simp [F,R,neg_sub,hm,hn]⟩

theorem boundF {x : ℝ} (hx : w.F.coeff x ≠ 0) : w.F.coeff x ≤ w.c := by
  obtain ⟨h₁,h₂⟩ := w.rangeF x hx
  have h := w.width x h₁ h₂
  rw [w.countA,mul_comm] at h
  exact le_of_mul_le_mul_right h (by linarith [w.positive,w.height])

/-- In (0,H/2) the integer difference between the two counts F and A
would lie strictly between zero and one. -/
theorem F_gap {x : ℝ} (hx : 0 < x) (hx' : x < w.H/2) : w.F.coeff x = 0 := by
  by_contra hn
  obtain ⟨m,hm⟩ := w.intF x
  obtain ⟨n,hn'⟩ := w.intA x
  have hp : 0 < w.F.coeff x := by
    exact lt_of_le_of_ne (by rw [hm]; positivity) (Ne.symm hn)
  have hu : x*w.F.coeff x < 1 := by
    calc
      _ < w.H/2 * w.F.coeff x := mul_lt_mul_of_pos_right hx' hp
      _ ≤ w.H/2 * w.c := mul_le_mul_of_nonneg_left (w.boundF hn) (by linarith)
      _ ≤ 1 := by linarith [w.height_count,w.apex_bound]
  have hl := mul_pos hx hp
  have he := w.countA x
  have hnm : n < m := by exact_mod_cast (show (n:ℝ) < m by linarith)
  have hmn : m < n+1 := by exact_mod_cast (show (m:ℝ) < n+1 by linarith)
  omega

theorem rangeL : Band w.L 0 w.H := by
  apply w.rangeF.factor (w.F_lo.trans_ne w.base_pos.ne') (w.F_hi.trans_ne w.base_pos.ne')
  rw [w.FL,zero_add,w.height]
  intro x hx
  rw [coeff_sub_apply,coeff_one,coeff_Y] at hx
  split_ifs at hx <;> grind

theorem L_lo : w.c*w.L.coeff 0 = 1 := by
  have h := congrArg (fun P : Series => P.coeff 0) w.FL
  simpa only [w.rangeF.at_zero w.rangeL,w.F_lo,coeff_sub_apply,coeff_one,coeff_Y,
    ite_true,zero_ne_one,ite_false,sub_zero] using h

theorem L_flip (x : ℝ) : w.L.coeff x = -w.L.coeff (w.H-x) := by
  have hr : Y w.d * rev w.F = w.F := by
    rw [F,map_add,mul_add,w.reverse_R]
    exact w.F_symm
  have h : w.L = -(Y w.H * rev w.L) := by
    apply mul_left_cancel₀ w.F_ne
    rw [w.FL,mul_neg,← hr,mul_mul_mul_comm,Y_mul,w.height,← map_mul,w.FL,map_sub,
      map_one,rev_Y,mul_sub,mul_one,Y_mul,add_neg_cancel,Y_zero,neg_sub]
  have he := congrArg (fun P : Series => P.coeff x) h
  simpa only [coeff_neg,neg_apply,coeff_Y_mul,coeff_rev,neg_sub] using he

theorem L_gap_left {x : ℝ} (hx : 0 < x) (hx' : x < w.H/2) : w.L.coeff x = 0 := by
  have h : (w.F*w.L).coeff x = 0 := by
    have hd := (w.rangeA _ (w.base.trans_ne w.base_pos.ne')).2
    have hu : x < 1 := by linarith [w.height]
    rw [w.FL,coeff_sub_apply,coeff_one,coeff_Y,ite_eq_right hx.ne',ite_eq_right hu.ne,sub_zero]
  rw [coeff_mul_apply_left,Finsupp.sum_eq_single (0:ℝ),w.F_lo,neg_zero,zero_add] at h
  · exact (mul_eq_zero.mp h).resolve_left w.base_pos.ne'
  · intro y hy hy'
    have hypos : 0 < y := lt_of_le_of_ne (w.rangeF y hy).1 hy'.symm
    have hxy : x < y := by
      by_contra! hl
      exact hy (w.F_gap hypos (hl.trans_lt hx'))
    rw [w.rangeL.zero (x := -y+x) (.inl (by linarith)),mul_zero]
  · simp

theorem L_gap {x : ℝ} (hx : 0 < x) (hx' : x < w.H) : w.L.coeff x = 0 := by
  rcases lt_trichotomy x (w.H/2) with h|h|h
  · exact w.L_gap_left hx h
  · have he := w.L_flip x
    rw [show w.H - x = x by linarith] at he
    linarith
  · rw [w.L_flip,w.L_gap_left (by linarith : 0 < w.H-x) (by linarith),neg_zero]

theorem L_eq : C w.c*w.L = 1-Y w.H := by
  apply series_ext
  intro x
  rw [coeff_C_mul,coeff_sub_apply,coeff_one,coeff_Y]
  by_cases hx : x = 0
  · subst x
    simp [w.L_lo,w.positive.ne]
  by_cases hh : x = w.H
  · subst x
    rw [w.L_flip,sub_self,mul_neg,w.L_lo]
    simp [hx]
  rw [ite_eq_right hx,ite_eq_right hh,sub_zero]
  by_cases hn : w.L.coeff x = 0
  · rw [hn,mul_zero]
  obtain ⟨h₁,h₂⟩ := w.rangeL x hn
  exact (hn (w.L_gap (lt_of_le_of_ne h₁ (Ne.symm hx)) (lt_of_le_of_ne h₂ hh))).elim

theorem size_height : k*w.H = w.c := by
  have h : w.F*(1-Y w.H) = C w.c*(1-Y 1) := by rw [← w.L_eq,mul_left_comm,w.FL]
  have he := congrArg (fun P : Series => mass (deriv P)) h
  simp [deriv_mul,deriv_sub,deriv_Y,deriv_C,w.F_mass] at he
  exact he

theorem size_apex : k*w.s = w.c^2 := by
  rw [← w.height_count,← mul_assoc,w.size_height,pow_two]

theorem base_nat : ∃ n : ℕ, 0 < n ∧ w.c = n := by
  obtain ⟨n,hn⟩ := w.intA 0
  rw [w.base] at hn
  exact ⟨n,by exact_mod_cast (show (0:ℝ) < n by rw [← hn]; exact w.base_pos),hn⟩

theorem square (hs : w.s ≤ 1) : ∃ h : ℕ, 0 < h ∧ k = h^2 := by
  obtain ⟨s,he⟩ := w.intA w.d
  rw [w.apex] at he
  have hp : 0 < s := by exact_mod_cast (show (0:ℝ) < s by linarith [w.apex_pos])
  have hu : s ≤ 1 := by exact_mod_cast (show (s:ℝ) ≤ 1 by linarith)
  obtain ⟨h,hh,hc⟩ := w.base_nat
  have hk := w.size_apex
  rw [he,show s = 1 by omega,Nat.cast_one,mul_one,hc] at hk
  exact ⟨h,hh,by exact_mod_cast hk⟩

include w in
theorem classify : ∃ h : ℕ, 0 < h ∧ (k = h^2 ∨ k = 2*h^2) := by
  by_cases hs : w.s ≤ 1
  · obtain ⟨h,hh,hk⟩ := w.square hs
    exact ⟨h,hh,.inl hk⟩
  obtain ⟨s,he⟩ := w.intA w.d
  rw [w.apex] at he
  have hp : 1 < s := by exact_mod_cast (show (1:ℝ) < s by linarith)
  have hu : s ≤ 2 := by exact_mod_cast (show (s:ℝ) ≤ 2 by linarith [w.apex_bound])
  obtain ⟨c,hc,hc'⟩ := w.base_nat
  have hk := w.size_apex
  rw [he,show s = 2 by omega,hc'] at hk
  have hi : k*2 = c^2 := by exact_mod_cast hk
  have hev : Even (c^2) := by rw [← hi]; exact even_two.mul_left k
  obtain ⟨h,rfl⟩ := (Nat.even_pow.mp hev).1
  refine ⟨h,by omega,.inr ?_⟩
  apply Nat.mul_right_cancel (m := 2) (by decide)
  rw [hi]
  ring

end Data
end Poly.TriAxis
