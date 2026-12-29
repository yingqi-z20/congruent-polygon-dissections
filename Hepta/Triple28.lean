module
public import Hepta.NoThird

@[expose] public section
noncomputable section
namespace Hepta.Q28
open Num Finset

theorem prim_seven {a : ℂ} (ha : a^7 = 1) (hn : a ≠ 1) : IsPrimitiveRoot a 7 := by
  have ho := (Nat.dvd_prime (by decide : Nat.Prime 7)).mp (orderOf_dvd_iff_pow_eq_one.mpr ha)
  have hh := ho.resolve_left (fun e => hn (orderOf_eq_one_iff.mp e))
  rw [← hh]
  exact IsPrimitiveRoot.orderOf _

theorem two_options {r z : ℂ} (hr : IsPrimitiveRoot r 7) (hz : z ≠ 0)
    (h : triple 1 r z = 2) : z = r^3 ∨ z = r^5 := by
  have hr' : r ≠ 0 := Num.nonzero (by decide) hr.pow_eq_one
  have hn : 1+r ≠ 0 := by
    intro e
    have he := hr.pow_eq_one
    rw [eq_neg_of_add_eq_zero_right e] at he
    norm_num at he
  have hs := hr.geom_sum_eq_zero (by decide)
  simp only [sum_range_succ,sum_range_zero,zero_add,pow_zero,pow_one] at hs
  rw [triple,inv_one] at h
  field_simp at h
  have hf : (1+r)*(z-r^3)*(z-r^5) = 0 := by
    linear_combination h - z*hs + (1+r)*r*hr.pow_eq_one
  rw [mul_assoc] at hf
  simpa [mul_eq_zero,sub_eq_zero] using (mul_eq_zero.mp hf).resolve_left hn

theorem pick_distinct {s : Finset (Fin 5)} {f : Fin 5 → ℂ}
    (hs : s.card = 3) (hf : ∀ i ∈ s, f i ^ 7 = 1) (ht : sqSum s f = 2) :
    ∃ i j k, s = {i,j,k} ∧ i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ f j ≠ f i := by
  obtain ⟨i,j,k,hij,hik,hjk,rfl⟩ := card_eq_three.mp hs
  by_cases e : f j = f i
  · refine ⟨i,k,j,congrArg (insert i) (pair_comm ..),hik,hij,hjk.symm,fun h => ?_⟩
    have hx := nonzero (by decide : 0 < 7) (hf i (by simp))
    simp [sqSum,hij,hik,hjk,e,h] at ht
    field_simp at ht
    norm_num at ht
  · exact ⟨i,j,k,rfl,hij,hik,hjk,e⟩

theorem triple_order {s : Finset (Fin 5)} {f : Fin 5 → ℂ}
    (hs : s.card = 3) (hf : ∀ i ∈ s, f i ^ 7 = 1) (ht : sqSum s f = 2) :
    ∃ i j k, s = {i,j,k} ∧ IsPrimitiveRoot (f j/f i) 7 ∧ f k/f i = (f j/f i)^3 := by
  obtain ⟨i,j,k,rfl,hij,hik,hjk,he⟩ := pick_distinct hs hf ht
  have ha := hf i (by simp)
  have hb := hf j (by simp)
  have hc := hf k (by simp)
  have na := nonzero (by decide : 0 < 7) ha
  have nb := nonzero (by decide : 0 < 7) hb
  have nc := nonzero (by decide : 0 < 7) hc
  have hr := prim_seven (a := f j/f i) (by rw [div_pow,hb,ha,div_one])
    ((div_eq_one_iff_eq na).not.mpr he)
  have ht' : triple 1 (f j/f i) (f k/f i) = 2 := by
    rw [← sq_scale (a := f) na] at ht
    simpa [triple,sqSum,hij,hik,hjk,div_self na,add_assoc] using ht
  rcases two_options hr (div_ne_zero nc na) ht' with hh|hh
  · exact ⟨i,j,k,rfl,hr,hh⟩
  refine ⟨j,i,k,insert_comm i j _,prim_seven (by rw [div_pow,ha,hb,div_one])
    ((div_eq_one_iff_eq nb).not.mpr (Ne.symm he)),?_⟩
  have he' : f k/f j * (f j/f i) = f k/f i := by field_simp
  have h₇ := hr.pow_eq_one
  rw [← he'] at hh
  rw [← inv_div (f j) (f i),inv_pow]
  apply mul_right_cancel₀ (div_ne_zero nb na)
  rw [hh]
  have h₈ : (f j / f i)^8 = f j/f i := by rw [pow_succ,h₇,one_mul]
  rw [← div_eq_inv_mul,eq_div_iff (pow_ne_zero _ (div_ne_zero nb na)),← pow_add]
  exact h₈

end Hepta.Q28

