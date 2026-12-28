module
public import Hepta.RotationPowers

/-! Rotation partners limit the orders of all singular characters. -/

@[expose] public section
noncomputable section
namespace Hepta
open Gr Num Finset
variable {L : Layout 7} {g : Fin 5 → Placement} {m k : ℕ}

def Twin (g : Fin 5 → Placement) :=
  ∃ i j, i ≠ j ∧ (g j).rev = (g i).rev ∧ (g j).u^7 = (g i).u^7

theorem Layout.HasRotation.twin (hr : L.HasRotation)
    (he : ∀ i z, (g i).atPt z = L.f i z) : Twin g := by
  obtain ⟨i,j,a,hij,ha,_,hf⟩ := hr
  have e (z) : (g j).atPt z = 0 + a * (g i).atPt z := by
    rw [he,he]
    simpa [Layout.rel] using hf (L.f i z)
  obtain ⟨hr,hu⟩ := Placement.relative e
  exact ⟨i,j,hij,hr,by rw [hu,mul_pow,ha,one_mul]⟩

namespace Diagram
variable (D : Diagram g m)

theorem twin_eq {i j} (hr : (g j).rev = (g i).rev) (hu : (g j).u^7 = (g i).u^7) :
    D.values j ^ 7 = D.values i ^ 7 := by
  simp only [values,← Circle.coe_pow,coeff_val,div_pow,hr,hu]

theorem twin_order (hg : L.realizes g) (he : ∀ i z, (g i).atPt z = L.f i z)
    (hu : L.turnOrder = m) (ht : Twin g) (h : D.Sing k) :
    atOrder m k ∣ 42 ∨ atOrder m k ∣ 28 := by
  have hm : 0 < m := hu ▸ L.order_pos
  obtain ⟨i,j,hij,hr,hp⟩ := ht
  let b := (g i).rev
  let a := raise D.values k
  have ha (i) : a i ^ m = 1 := by rw [show a i = D.values i^k from rfl,pow_right_comm,D.val_pow,one_pow]
  obtain ⟨v,hv,hc⟩ := lift_values hm ha
  have := cyc_ext hm
  have := IsCyclotomicExtension.finiteDimensional {m} ℚ (Cyc m)
  have hf (l) : IsOfFinOrder (v l) := isOfFinOrder_iff_pow_eq_one.mpr ⟨_,hm,hv l⟩
  have heq : v i ^ 7 = v j ^ 7 := by
    apply Subtype.ext
    change (v i:ℂ)^7 = (v j:ℂ)^7
    simp only [hc,a,raise]
    rw [pow_right_comm _ k,pow_right_comm _ k,D.twin_eq hr hp]
  have hv' : sqSum (part g b) v = sqSum (part g (!b)) v := by
    apply Subtype.ext
    simpa [sqSum,hc,a] using (D.sing_at (b:=b)).mp h
  have hmap {s : Finset (Fin 5)} {l} (hh : SamePower s v l) : SamePower s a l := by
    intro u h₁ w h₂
    simpa [hc] using congrArg (fun x : Cyc m => (x:ℂ)) (hh u h₁ w h₂)
  rcases twin_power hf (part_card g b) (card_pos.mp (part_pos hg _))
      (mem_part.mpr rfl) (mem_part.mpr hr) hij heq hv' with ⟨x,y⟩|⟨x,y⟩
  · exact .inl (D.order_dvd hm he hu (same_both (hmap x) (hmap y)))
  exact .inr (D.order_dvd hm he hu (same_both (hmap x) (hmap y)))

theorem twin_simple (hg : L.realizes g) (ht : Twin g) (k) : ¬D.Double k := by
  intro h
  obtain ⟨i,j,hij,hr,hp⟩ := ht
  let b := (g i).rev
  have h₀ := part_pos hg (!b)
  have h₁ := part_card g b
  have hi : i ∈ part g b := mem_part.mpr rfl
  have hj : j ∈ part g b := mem_part.mpr hr
  obtain ⟨v,hv,hiv,hjv,hc⟩ := rest _ hi hj hij
  have h₂ := D.sum_zero h b
  rw [sumAt,hv,sum_insert (by simp [hij,hiv]),sum_insert hjv] at h₂
  have he : ((D.coeff i).val ^ k) ^ 7 = ((D.coeff j).val ^ k) ^ 7 := by
    apply Circle.ext
    rw [Circle.coe_pow,Circle.coe_pow,Circle.coe_pow,Circle.coe_pow]
    change (D.values i^k)^7 = (D.values j^k)^7
    rw [pow_right_comm _ k,pow_right_comm _ k,D.twin_eq hr hp]
  rcases (show v.card=0 ∨ v.card=1 ∨ (part g b).card=4 by omega) with hh|hh|hh
  · rw [card_eq_zero.mp hh,sum_empty,add_zero] at h₂
    have hx : (D.values i^k)^7 = (D.values j^k)^7 := by
      rw [pow_right_comm _ k,pow_right_comm _ k,D.twin_eq hr hp]
    rw [eq_neg_of_add_eq_zero_left h₂,(by decide : Odd 7).neg_pow] at hx
    have hh : 2 * (D.values j^k)^7 = 0 := by linear_combination -hx
    exact mul_ne_zero (by norm_num) (pow_ne_zero _ (pow_ne_zero _ (Circle.coe_ne_zero _))) hh
  · obtain ⟨l,rfl⟩ := card_eq_one.mp hh
    rw [sum_singleton,← add_assoc] at h₂
    simp only [values,← Circle.coe_pow] at h₂
    exact (by decide : ¬3 ∣ 7) (triangle_three h₂ he)
  exact D.no_double_four hh k h

end Diagram
end Hepta
