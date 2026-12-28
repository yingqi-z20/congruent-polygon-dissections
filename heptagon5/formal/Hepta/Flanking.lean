module
public import Hepta.AdjacentMode

@[expose] public section
noncomputable section
namespace Hepta.Diagram
open Complex Jet
open scoped ComplexConjugate

open Finset Gr WeightMoment
variable {L : Layout 7} {g : Fin 5 → Placement} {m j k : ℕ} (D : Diagram g m)

theorem sum_opposite (h : m ∣ j+k) (b) :
    D.sumAt k b = conj (D.sumAt j b) := by
  rw [sumAt,sumAt,map_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [← inv_eq_conj (by rw [norm_pow,values,Circle.norm_coe,one_pow])]
  apply eq_inv_of_mul_eq_one_left
  rw [← pow_add,Nat.add_comm]
  obtain ⟨l,e⟩ := h
  rw [e,pow_mul,D.val_pow,one_pow]

theorem sing_opposite (h : m ∣ j+k) (hs : D.Sing j) : D.Sing k := by
  rw [D.sing_iff,D.sum_opposite h,D.sum_opposite h]
  simpa using congrArg (starRingEnd ℂ) ((D.sing_iff j).mp hs)

theorem agree_opposite (h : m ∣ j+k) (ha : D.agrees j) : D.agrees k := by
  rw [agrees,D.sum_opposite h,D.sum_opposite h,ha]

theorem sing_pos (hm : 0 < m) (hs : D.Sing j) : 0 < j := by
  by_contra! h
  apply D.not_one hm hs
  apply Nat.eq_one_of_dvd_one
  rw [at_dvd hm,show j=0 by omega,zero_mul]
  exact dvd_zero _

/-- A singular multiple of seven which does not match the symmetric forcing
has two singular odd neighbours. Reflecting the Fourier index gives the second. -/
theorem flanking (hm : 0 < m) (hu : ∀ b, D.origin b = 1) (hg : L.realizes g)
    (hs : D.Sing j) (h : 7 ∣ j) (ha : ¬ D.agrees j) :
    Even j ∧ ∃ l, j = l+1 ∧ D.Sing l ∧ D.Sing (j+1) := by
  have he : Even j := Nat.not_odd_iff_even.mp fun ho => ha (D.odd_match hu hg hs h ho)
  have hp := D.sing_pos hm hs
  refine ⟨he,j-1,by omega,?_,?_⟩
  · by_contra hn
    apply ha
    obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
    exact D.even_match hu hg hs h he hn
  let k := j*(2*m-1)
  have e : j+k = m*(2*j) := by
    rw [show j+k = j*(1+(2*m-1)) by simp [k,mul_add],show 1+(2*m-1)=2*m by omega]
    ring
  have hd : m ∣ j+k := ⟨_,e⟩
  have h₁ : 7 ∣ k := dvd_mul_of_dvd_left h _
  have h₂ : Even k := he.mul_right _
  have h₃ := D.sing_opposite hd hs
  have h₄ : ¬D.agrees k := fun hk => ha (D.agree_opposite (by rwa [Nat.add_comm]) hk)
  obtain ⟨l,hl⟩ := Nat.exists_eq_succ_of_ne_zero (D.sing_pos hm h₃).ne'
  rw [hl] at hd h₁ h₂ h₃ h₄
  apply D.sing_opposite (j:=l) (by rwa [show l+(j+1)=j+l.succ by omega])
  exact by_contra fun hn => h₄ (D.even_match hu hg h₃ h₁ h₂ hn)

end Hepta.Diagram

