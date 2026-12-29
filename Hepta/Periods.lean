module
public import Hepta.Fifth

@[expose] public section
noncomputable section
namespace Hepta
open Finset Function

def atOrder (m k : ℕ) : ℕ := orderOf (root m ^ k)

variable {m k l : ℕ}

theorem at_dvd (hm : 0 < m) : atOrder m k ∣ l ↔ m ∣ k*l := by
  rw [atOrder,orderOf_dvd_iff_pow_eq_one,← pow_mul,(root_primitive hm).pow_eq_one_iff_dvd]

theorem at_period (hm : 0 < m) (k) : atOrder m k ∣ m :=
  (at_dvd hm).mpr (dvd_mul_left _ _)

theorem at_pos (hm : 0 < m) (k) : 0 < atOrder m k :=
  Nat.pos_of_dvd_of_pos (at_period hm k) hm

theorem at_le (hm : 0 < m) {s : Finset (Fin m)} (hl : 0 < l)
    (h : ∀ j ∈ s, atOrder m j.val = l) : s.card ≤ l.totient := by
  rw [← Complex.card_primitiveRoots]
  apply card_le_card_of_injOn (fun i : Fin m => root m ^ i.val)
  · intro i hi
    apply (mem_primitiveRoots hl).mpr
    rw [← h i hi]
    exact IsPrimitiveRoot.orderOf _
  · intro i _ j _ he
    exact Fin.ext ((root_primitive hm).pow_inj i.isLt j.isLt he)

def modes (m l : ℕ) : Finset (Fin m) := univ.filter (fun k => atOrder m k.val = l)

@[simp] theorem mem_modes {j : Fin m} : j ∈ modes m l ↔ atOrder m j.val = l := by
  simp [modes]

theorem modes_le (hm : 0 < m) (hl : 0 < l) : (modes m l).card ≤ l.totient :=
  at_le hm hl (fun _ hi => mem_modes.mp hi)

namespace Diagram
open Num Gr
variable {L : Layout 7} {g : Fin 5 → Placement} (D : Diagram g m)

def Centered := ∀ b, ∃ i ∈ part g b, D.values i = 1

theorem centered_of (hg : L.realizes g) (hp : HasPeriod g m) :
    ∃ D : Diagram g m, D.Centered := by
  obtain ⟨⟨i,hi⟩,⟨j,hj⟩⟩ := L.both_signs hg
  let a := fun b : Bool => if b then (g j).u else (g i).u
  have h (k) : normCoeffs g a k ^ m = 1 := by
    rw [normCoeffs,div_pow,div_eq_one]
    dsimp only [a]
    split
    · next e => exact hp k j (e.trans hj.symm)
    · next e => exact hp k i ((Bool.eq_false_iff.mpr e).trans hi.symm)
  refine ⟨⟨a,h⟩,fun b => ?_⟩
  cases b
  · exact ⟨i,mem_part.mpr hi,by simp [values,coeff_val,hi,a]⟩
  · exact ⟨j,mem_part.mpr hj,by simp [values,coeff_val,hj,a]⟩

theorem centered_pow (hc : D.Centered) {b : Bool} (h : SamePower (part g b) (raise D.values k) l) :
    ∀ i ∈ part g b, (D.values i ^ k) ^ l = 1 := by
  obtain ⟨j,hj,he⟩ := hc b
  intro i hi
  exact (h i hi j hj).trans (by simp [raise,he])

theorem of_period (h : HasPeriod g l) (b : Bool) :
    SamePower (part g b) D.values l := by
  intro i hi j hj
  have e := (mem_part.mp hi).trans (mem_part.mp hj).symm
  simp only [values,← Circle.coe_pow,coeff_val,div_pow,h i j e,e]

theorem of_period_pow (hc : D.Centered) (h : HasPeriod g l) (i) :
    D.values i ^ l = 1 := by
  obtain ⟨j,hj,he⟩ := hc (g i).rev
  exact (D.of_period h _ i (mem_part.mpr rfl) j hj).trans (by rw [he,one_pow])

theorem has_period (h : ∀ b, SamePower (part g b) D.values l) :
    HasPeriod g l := by
  intro i j e
  have hu := h (g j).rev i (mem_part.mpr e) j (mem_part.mpr rfl)
  simp only [values,← Circle.coe_pow,coeff_val,div_pow,e] at hu
  have hw := Circle.coe_injective hu
  simp only [div_eq_mul_inv] at hw
  exact mul_right_cancel hw

theorem order_dvd (hm : 0 < m) (he : ∀ i z, (g i).atPt z = L.f i z)
    (ho : L.turnOrder = m) (h : ∀ b, SamePower (part g b) (raise D.values k) l) :
    atOrder m k ∣ l := by
  apply (at_dvd hm).mpr
  have hp : HasPeriod g (k*l) := by
    apply D.has_period
    intro b i hi j hj
    rw [pow_mul,pow_mul]
    exact h b i hi j hj
  have ht := Layout.turn_dvd ((Layout.period_iff he).mpr hp)
  rwa [ho] at ht

theorem at_pow (hm : 0 < m) (k) (i) : (D.values i^k)^atOrder m k = 1 := by
  rw [← pow_mul]
  apply orderOf_dvd_iff_pow_eq_one.mp
  exact (orderOf_dvd_iff_pow_eq_one.mpr (D.val_pow i)).trans
    ((at_dvd hm).mp (dvd_refl _))

theorem same_both {b : Bool} {a : Fin 5 → ℂ} (h₁ : SamePower (part g b) a k)
    (h₂ : SamePower (part g (!b)) a k) : ∀ c, SamePower (part g c) a k := by
  cases b <;> rintro (_|_) <;> assumption

theorem sing_at {b : Bool} : D.Sing k ↔ sqSum (part g b) (raise D.values k) =
    sqSum (part g (!b)) (raise D.values k) := by
  cases b
  · rfl
  · exact eq_comm

theorem double_sing {k} (h : D.Double k) : D.Sing k := by
  rw [sing_iff,h.1,h.2]

end Diagram
end Hepta

