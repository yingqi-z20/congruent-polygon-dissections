module
public import Hepta.Flanking
public import Hepta.NoZeroBlock

@[expose] public section
noncomputable section
namespace Hepta.Diagram
open Complex Jet
open scoped ComplexConjugate

open Finset Gr WeightMoment
variable {L : Layout 7} {g : Fin 5 → Placement} {m j k : ℕ} (D : Diagram g m)

theorem double_opposite (h : m ∣ j+k) (hs : D.Double j) : D.Double k := by
  simp [Double,D.sum_opposite h,hs.1,hs.2]

theorem prev_double (hu : ∀ b, D.origin b = 1) (hg : L.realizes g) (hd : D.Double (j+1))
    (h : 7 ∣ j+1) (ho : Even (j+1)) : D.Sing j := by
  by_contra hp
  have hz : WeightMoment.coeff L 1 j = 0 := by
    apply (D.base j).eq_zero (mt (D.sing_base j).mpr hp)
    funext b
    rw [D.in_phase hu,eval_first hg,rhs_off (show ¬7 ∣ j by omega),Pi.zero_apply]
  have hc : (root 7)^2-1 ≠ 0 := sub_ne_zero.mpr (mt
    ((root_primitive (by decide : 0 < 7)).pow_eq_one_iff_dvd 2).mp (by decide))
  have hh := eval_second hg j false
  rw [hz,rhs_even h ho] at hh
  have hw : (D.base (j+1)).act (WeightMoment.coeff L 2 (j+1)) false = (root 7^2-1)*14 := by
    rw [D.in_phase hu]
    simpa [WeightMoment.value] using hh
  rw [D.plain_panel,Panel.act_false,hd.1,hd.2,zero_mul,zero_mul,zero_add] at hw
  exact (mul_ne_zero hc (by norm_num : (14:ℂ) ≠ 0)) hw.symm

theorem double_flanking (hm : 0 < m) (hu : ∀ b, D.origin b = 1) (hg : L.realizes g)
    (hs : D.Double j) (h : 7 ∣ j) : ∃ l, Odd l ∧ j=l+1 ∧ D.Sing l ∧ D.Sing (l+2) := by
  have he : Even j := by
    rw [Nat.even_iff]
    obtain ⟨k,rfl⟩ := h
    rw [Nat.mul_comm] at hs
    have h' : ¬Odd k := fun ho => D.double_seven hg ho hs
    rw [Nat.odd_iff] at h'
    omega
  have hp := D.sing_pos hm (D.double_sing hs)
  refine ⟨j-1,by rw [Nat.odd_iff];rw [Nat.even_iff] at he;omega,by omega,?_,?_⟩
  · obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
    exact D.prev_double hu hg hs h he
  rw [show j-1+2=j+1 by omega]
  let k := j*(2*m-1)
  have e : j+k = m*(2*j) := by
    rw [show j+k = j*(1+(2*m-1)) by simp [k,mul_add],show 1+(2*m-1)=2*m by omega]
    ring
  have hd : m ∣ j+k := ⟨_,e⟩
  have h₁ : 7 ∣ k := dvd_mul_of_dvd_left h _
  have h₂ : Even k := he.mul_right _
  have h₃ := D.double_opposite hd hs
  obtain ⟨l,hl⟩ := Nat.exists_eq_succ_of_ne_zero (D.sing_pos hm (D.double_sing h₃)).ne'
  rw [hl] at hd h₁ h₂ h₃
  apply D.sing_opposite (j:=l) (by rwa [show l+(j+1)=j+l.succ by omega])
  exact D.prev_double hu hg h₃ h₁ h₂

end Hepta.Diagram

