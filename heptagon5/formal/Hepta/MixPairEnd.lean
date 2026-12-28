module
public import Hepta.MixPose

@[expose] public section
noncomputable section
namespace Hepta.Mix
open Complex
open scoped ComplexConjugate

open Real (pi)
open Q42 Gap


theorem refl_gap {A B l T : ℂ} (ha : A^7=1) (hb : B^7=1) (hne : A≠B)
    (hu : ‖l‖=1) (hh : T+l*conj T=0) (hl : l^7≠1)
    (hx : T+l*conj B∈frame 7 1) (hy : T+l*conj A∈frame 7 1) :
    (l/(A*B)).re≤(ρ^6).re := by
  have hA : A≠0 := fun he => by simp [he] at ha
  have hB : B≠0 := fun he => by simp [he] at hb
  have hl₀ : l≠0 := norm_ne_zero_iff.mp (hu.trans_ne one_ne_zero)
  let v := l/(A*B)
  let y := (T+l*conj A)/B-1
  have h₁ : 1+conj y∈frame 7 1 := by
    rw [show 1+conj y=conj (1+y) by rw [map_add,map_one]]
    apply Mirror.Hub.in_flip
    unfold y
    rw [add_sub_cancel]
    apply (spin_frame hb).mp
    rwa [mul_div_cancel₀ _ hB]
  have he : 1-v*conj y=(T+l*conj B)/A := by
    unfold v y
    rw [map_sub,map_one,map_div₀,map_add,map_mul,conj_conj,← inv_eq_conj hu,
      ← inv_eq_conj (unit7 hb)]
    field_simp
    linear_combination -B*hh
  have h₂ : 1-v*conj y∈frame 7 1 := by
    rw [he]
    apply (spin_frame ha).mp
    rwa [mul_div_cancel₀ _ hA]
  by_cases hz : y=0
  · have e₁ : T+l*conj A=B := (div_eq_one_iff_eq hB).mp (sub_eq_zero.mp hz)
    rw [hz,map_zero,mul_zero,sub_zero] at he
    have e₂ : T+l*conj B=A := (div_eq_one_iff_eq hA).mp he.symm
    rw [← inv_eq_conj (unit7 ha)] at e₁
    rw [← inv_eq_conj (unit7 hb)] at e₂
    have ew : l=A*B := by
      apply mul_right_cancel₀ (sub_ne_zero.mpr hne)
      field_simp at e₁ e₂
      linear_combination A*e₂-B*e₁
    exact False.elim (hl (by rw [ew,mul_pow,ha,hb,one_mul]))
  exact arc_bound (by rw [norm_div,hu,norm_mul,unit7 ha,unit7 hb,one_mul,div_one])
    ((map_ne_zero_iff _ (RingHom.injective _)).mpr hz) h₁ h₂

end Hepta.Mix

