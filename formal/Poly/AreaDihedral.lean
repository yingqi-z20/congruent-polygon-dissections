module

public import Poly.AreaSigned

@[expose] public section

/-! For odd n and angles in the aligned D_(2n) the sharper ratio
2n/k lies in the ring of the translations and n-th roots of unity. -/

noncomputable section
namespace Poly.Area
open Hepta Set Complex Function Common Diam
open scoped ComplexConjugate

variable {n k M : ℕ} {D : Dissection n k} {R : RingC}

namespace Aligned
variable (H : Aligned D)
include H

theorem reduced (L : Shifts n) (hn : 5 ≤ n) (ho : Odd n)
    (hv : crown n 1 ⊆ L.P) (ht : ∀ a i, sym n a (D.f i 0) ∈ L.P) :
    (signedOrbit D).Reduced L := by
  intro d hd w hshift hw
  have hf (v : ℂ → ℂ) (hv' : ∀ a ∈ L.P, ∀ b ∈ L.P, foot d a = foot d b → v a = v b) :
      ev d v (frame n 1) = 0 := by
    let Y : Chain Unit := ⟨fun _ => frame n 1,fun _ => 1,fun _ => frame_region D⟩
    have hY : Y.onShifts L := by
      intro u hu z hz
      have hb : Body (frame n 1) := frame_body ho.pos (frame_thick D) 1
      apply hv
      apply frame_vertex hn norm_one hb hu
      simpa [Y,Chain.flow] using hz
    simpa only [Y,Chain.value,Fintype.sum_unique,one_smul] using
      Y.value_zero_of_onShifts L hY hd v hv'
  have h := H.value ho (ev d w) (fun h p => ev_add hd w h p)
    (fun hp a i => hshift _ hp _ (ht a i))
  have h' := H.value ho (fun P => ev d w (opposite P))
    (fun h p => ev_add hd w (h.image (IsometryEquiv.neg ℂ)) (fun i => region_opp (p i)))
    (fun hp a i => by
      rw [opposite_shift]
      exact hshift _ (region_opp hp) _ (L.P.neg_mem (ht a i)))
  rw [hf w hw,mul_zero] at h
  rw [avg_opp,avg_opp,opposite_opposite,ev_opp,hf _ (by
    intro a ha b hb he
    exact hw _ (L.P.neg_mem ha) _ (L.P.neg_mem hb) (by rw [foot_neg,foot_neg,he])),mul_zero] at h'
  have hsum := mix_add D (avg n (ev d w) D.P) (avg n (ev d w) (opposite D.P))
  rw [h,h',zero_add] at hsum
  have he := (mul_eq_zero.mp hsum.symm).resolve_left (Nat.cast_ne_zero.mpr (copies_pos D).ne')
  rw [add_eq_zero_iff_neg_eq.mp he |>.symm,mix_opposite] at h
  rw [signed_sum]
  exact (mul_eq_zero.mp h).resolve_left (H.unbalanced hn ho)

theorem area_eq (hn : 5 ≤ n) (ho : Odd n) :
    (signedOrbit D).value (totalArea (root n-1)) / (2*n:ℂ) =
      (2*n:ℂ)/k * (root n-(root n)⁻¹) := by
  have hd : root n-1 ≠ 0 := sub_ne_zero.mpr ((root_primitive ho.pos).ne_one (by omega))
  have h := H.value ho (totalArea (root n-1))
    (fun h p => (totalArea_stable hd).add h p) (fun hp _ _ => totalArea_shift hd hp _)
  rw [← avg_opp] at h
  have hb : Body (frame n 1) := frame_body ho.pos (frame_thick D) 1
  simp only [totalArea_opp,mix_same,totalArea_frame hn ho hb] at h
  have hk : (k:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (copies_pos D).ne'
  have hn' : (n:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr ho.pos.ne'
  rw [signed_sum,div_mul_eq_mul_div,div_eq_div_iff (mul_ne_zero two_ne_zero hn') hk]
  linear_combination h

theorem scaled_ring (hn : 5 ≤ n) (ho : Odd n) (hc : ConjClosed R) (hr : root n ∈ R)
    (ht : ∀ i, (M:ℂ)*D.f i 0 ∈ R) : (M:ℂ)^2 * ((2*n:ℂ)/k) ∈ R := by
  let L := scaled M R ho hr
  have hv : crown n 1 ⊆ L.P := by
    intro z hz
    exact R.mul_mem (R.natCast_mem _) (root_mem_of_dvd ho.pos hr (dvd_refl n)
      ((show z^n = 1^n from hz).trans (one_pow _)))
  have ht' (a : Bool × Fin n) (i : Fin k) : sym n a (D.f i 0) ∈ L.P := by
    change (M:ℂ)*sym n a (D.f i 0) ∈ R
    rw [sym_apply,mul_left_comm]
    apply R.mul_mem (R.pow_mem hr _)
    split
    · simpa using hc (ht i)
    · exact ht i
  have hd : root n-1 ≠ 0 := sub_ne_zero.mpr ((root_primitive ho.pos).ne_one (by omega))
  have hx := (signedOrbit D).area_mem L ho (signed_symmetric D ho.pos) (H.reduced L hn ho hv ht') hd
  rw [H.area_eq hn ho] at hx
  have hne : n ≠ 6 := by have := Nat.odd_iff.mp ho; omega
  have h := L.rational ho hr hc (M := M) (fun _ hz => hz) hn hne hr
    (a := 2*n) (copies_pos D) (by push_cast; exact hx)
  push_cast at h
  exact h

theorem ring (hn : 5 ≤ n) (ho : Odd n) (hc : ConjClosed R) (hr : root n ∈ R)
    (ht : ∀ i, D.f i 0 ∈ R) : (2*n:ℂ)/k ∈ R := by
  simpa using H.scaled_ring (M := 1) hn ho hc hr (by simpa using ht)

theorem scaled_dvd (hn : 5 ≤ n) (ho : Odd n)
    (ht : ∀ i, IsIntegral ℤ ((M:ℂ)*D.f i 0)) : k ∣ M^2 * (2*n) := by
  apply Denom.divides_of_integral (copies_pos D)
  have h := H.scaled_ring (R := integralClosure ℤ ℂ) (M := M) hn ho
    (fun _ hx => intg_conj hx) ((root_primitive ho.pos).isIntegral ho.pos) ht
  rw [mem_integralClosure_iff] at h
  push_cast
  rw [mul_div_assoc]
  exact h

theorem dvd (hn : 5 ≤ n) (ho : Odd n) (ht : ∀ i, IsIntegral ℤ (D.f i 0)) : k ∣ 2*n := by
  simpa using H.scaled_dvd (M := 1) hn ho (by simpa using ht)

end Aligned
end Poly.Area
