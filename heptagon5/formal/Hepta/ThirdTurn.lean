module
public import Hepta.AllSigns

@[expose] public section
noncomputable section
namespace Hepta.Gr
open Finset Complex
open scoped ComplexConjugate
variable {m k : ℕ} {g : Fin 5 → Placement}

theorem triangle_three {x y z : Circle} (h : (x:ℂ)+y+z = 0) (he : x^m = y^m) :
    3 ∣ m := by
  have hc : ((x:ℂ)+y) * conj (x+y:ℂ) = 1 := by
    rw [eq_neg_of_add_eq_zero_left h,map_neg,neg_mul_neg,← inv_eq_conj (Circle.norm_coe z),
      mul_inv_cancel₀ (Circle.coe_ne_zero _)]
  rw [map_add,← inv_eq_conj (Circle.norm_coe x),← inv_eq_conj (Circle.norm_coe y)] at hc
  have h₀ := Circle.coe_ne_zero x
  have h₁ := Circle.coe_ne_zero y
  field_simp at hc
  have hh : (x:ℂ)^2 + (x:ℂ)*y + (y:ℂ)^2 = 0 := by linear_combination hc
  have hu : (x/y)^3 = 1 := by
    rw [div_pow,div_eq_one]
    apply Circle.ext
    rw [Circle.coe_pow,Circle.coe_pow]
    linear_combination ((x:ℂ)-y)*hh
  have hn : x/y ≠ 1 := by
    intro e
    rw [div_eq_one.mp e] at hh
    have he' : (3:ℂ)*y^2 = 0 := by linear_combination hh
    exact mul_ne_zero (by norm_num) (pow_ne_zero _ h₁) he'
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have ho := orderOf_eq_prime hu hn
  rw [← ho]
  exact orderOf_dvd_iff_pow_eq_one.mpr (by rw [div_pow,div_eq_one,he])

theorem triangle_phase (hp : HasPeriod g m) {i j l : Fin 5}
    (h : (phase k (g i):ℂ) + phase k (g j) + phase k (g l) = 0) : 3 ∣ m := by
  by_cases e : (g i).rev = (g j).rev
  · exact triangle_three h (phase_period hp k i j e)
  by_cases e' : (g i).rev = (g l).rev
  · rw [add_right_comm] at h
    exact triangle_three h (phase_period hp k i l e')
  have en : (g j).rev = (g l).rev := by
    cases hi : (g i).rev <;> simp [hi] at e e' <;> rw [e,e']
  rw [add_assoc,add_comm] at h
  exact triangle_three h (phase_period hp k j l en)

theorem triangle_rest (hp : HasPeriod g m) {s : Finset (Fin 5)} (hc : s.card = 3)
    (h : ∑ l ∈ s, (phase k (g l):ℂ) = 0) : 3 ∣ m := by
  obtain ⟨a,b,c,hab,hac,hbc,rfl⟩ := card_eq_three.mp hc
  simp [hab,hac,hbc,← add_assoc] at h
  exact triangle_phase hp h

theorem cancelling (hp : HasPeriod g m) (hs : balanced g k) {i j : Fin 5}
    (hn : i ≠ j) (h : (phase k (g i):ℂ) + phase k (g j) = 0) : 3 ∣ m := by
  have hh := phase_sum hs
  have hj : j ∈ univ.erase i := by simp [hn.symm]
  rw [← sum_erase_add _ _ (mem_univ i),← sum_erase_add _ _ hj] at hh
  refine triangle_rest (k := k) hp (s := (univ.erase i).erase j) ?_ ?_
  · rw [card_erase_of_mem hj,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]
  · linear_combination hh - h

theorem twin_three (hm : 0 < m) (hp : HasPeriod g m) (hs : balanced g k) {i j : Fin 5}
    (hn : i ≠ j) (hr : (g i).rev = (g j).rev) (hu : (g i).u^k = (g j).u^k) : 3 ∣ m := by
  have hj : j ∈ univ.erase i := by simp [hn.symm]
  let s := (univ.erase i).erase j
  have hc : s.card = 3 := by
    unfold s
    rw [card_erase_of_mem hj,card_erase_of_mem (mem_univ _),card_univ,
      Fintype.card_fin]
  obtain ⟨a,b,c,hab,hac,hbc,he⟩ := card_eq_three.mp hc
  have ht : phase k (g i) = phase k (g j) := by simp [phase,hr,inv_pow,hu]
  have hh := phase_sum hs
  rw [← sum_erase_add _ _ (mem_univ i),← sum_erase_add _ _ hj,show (univ.erase i).erase j = _ from he,← ht] at hh
  simp only [sum_insert (by simp [hab,hac] : a ∉ ({b,c} : Finset (Fin 5))),
    sum_insert (by simp [hbc] : b ∉ ({c} : Finset (Fin 5))),sum_singleton] at hh
  let A := fun l => (phase k (g l):ℂ)
  have hne : A i ≠ 0 := Circle.coe_ne_zero _
  have hq : A a / A i + A b / A i + A c / A i + 2 = 0 := by
    field_simp
    dsimp [A]
    linear_combination hh
  have aux (l) (hl : l ∈ s) (e : A l/A i = -1) : 3 ∣ m := by
    have hn' := (mem_erase.mp (mem_erase.mp hl).2).1
    apply cancelling hp hs hn'
    change A l + A i = 0
    rw [(div_eq_iff hne).mp e,neg_one_mul,neg_add_cancel]
  have hf (l) := twin_fin hs hn hr hu l hm hp
  rcases Num.opposite_complex (hf a) (hf b) (hf c) hq with eq|eq|eq
  · exact aux a (by simp [he]) eq
  · exact aux b (by simp [he]) eq
  · exact aux c (by simp [he]) eq

end Hepta.Gr
