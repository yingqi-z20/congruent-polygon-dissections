module
public import Hepta.TriadProj

@[expose] public section
noncomputable section
namespace Hepta.Triad
open Complex Jet
open scoped ComplexConjugate


namespace Model
variable {M : Model} {r s t : ℂ}

theorem slope (hr : M.P r=0) (hs : M.P s=0) (hne : r ≠ s) :
    M.B * (r+s) + (M.T+conj M.T) = 0 := by
  apply mul_left_cancel₀ (sub_ne_zero.mpr hne)
  rw [mul_zero]
  unfold P at hr hs
  linear_combination hr-hs

theorem three (hr : M.P r=0) (hs : M.P s=0) (ht : M.P t=0)
    (hrs : r ≠ s) (hrt : r ≠ t) (hst : s ≠ t) :
    M.B = 0 ∧ M.T + conj M.T = 0 := by
  have e := slope hr hs hrs
  have b : M.B=0 := by
    apply mul_right_cancel₀ (sub_ne_zero.mpr hst)
    rw [zero_mul]
    linear_combination e - slope hr ht hrt
  exact ⟨b,by simpa [b] using e⟩

theorem separate {i j : Fin M.m} (he : i.val%3=j.val%3) (hv : M.v i = M.v j) :
    i=j := by
  have ha : (M.a:ℂ)^i.val = (M.a:ℂ)^j.val := by
    rw [v,v,he] at hv
    split at hv
    · exact hv
    exact (starRingEnd ℂ).injective hv
  have co (k : ℕ) : (M.a:ℂ)^k = (M.a:ℂ)^(k%3) * ((M.a:ℂ)^3)^(k/3) := by
    rw [← pow_mul,← pow_add,Nat.mod_add_div]
  rw [co i.val,co j.val,he] at ha
  have h₁ : i.val < 3*M.q := i.isLt
  have h₂ : j.val < 3*M.q := j.isLt
  have eq := (IsPrimitiveRoot.orderOf ((M.a:ℂ)^3)).pow_inj (i:=i.val/3) (j:=j.val/3)
    (show i.val/3 < M.q by omega) (show j.val/3 < M.q by omega)
    (mul_left_cancel₀ (pow_ne_zero _ (Circle.coe_ne_zero M.a)) ha)
  exact Fin.ext (by omega)

def Good (M : Model) (i : Fin M.m) : Prop := i.val%3 ≠ 0 ∧ M.P (M.v i)=0

theorem bound [DecidablePred M.Good] (h : ¬(M.B=0 ∧ M.T+conj M.T=0)) :
    Fintype.card { i // M.Good i } ≤ 4 := by
  classical
  let I := {i // M.Good i}
  by_cases hi : Nonempty I
  · obtain ⟨k⟩ := hi
    let f (i : I) := (decide (i.val.val%3=1),decide (M.v i.val=M.v k.val))
    have hf : Function.Injective f := by
      intro i j e
      have hx := decide_eq_decide.mp (Prod.mk.inj e).1
      have hy := decide_eq_decide.mp (Prod.mk.inj e).2
      have h₁ := i.property.1
      have h₂ := j.property.1
      apply Subtype.ext
      apply separate (by omega)
      by_cases he : M.v i.val=M.v k.val
      · exact he.trans (hy.mp he).symm
      by_contra hij
      exact h (three i.property.2 j.property.2 k.property.2 hij he (mt hy.mpr he))
    exact (Fintype.card_le_of_injective f hf).trans (by decide)
  · have h0 : ¬ 0 < Fintype.card I := mt Fintype.card_pos_iff.mp hi
    show Fintype.card I ≤ 4
    omega

theorem Fits.centered {L : Layout 7} (h : M.Fits L) : M.B=0 ∧ M.T+conj M.T=0 := by
  classical
  have hh : 4 * groups M.m ≤ Fintype.card {i // M.Good i} := by
    apply M.diagram.need_coordinates h.realizes h.seven (fun i => i.val.val) (fun _ => false)
    intro u w y hu hz i
    have e : u i.val false = 0 := by
      by_contra he
      exact he (hz ⟨i,fun hi => he (by rw [vanish hu hi,Pi.zero_apply]),root_of_active hu he⟩)
    funext b
    cases b <;> simp [opposite hu,e]
  by_contra hn
  have := h.large.trans (hh.trans (bound hn))
  omega

end Model
end Hepta.Triad

