module
public import Hepta.HexEven

@[expose] public section
noncomputable section
namespace Hepta.Mirror.Hex
open Complex Jet
open scoped ComplexConjugate

open Gr Finset
variable (M : Hex) {j k : ℕ}


variable {v w y : ℕ → Duo}

theorem early (ne : M.A≠M.B) (hs : M.D.Strand v w y) (hk : k%6=3) :
    line M.C M.d M.u ((M.u:ℂ)^(k+2)) * v (k+2) false +
    (((M.u:ℂ)^(k+2))^2+(M.u:ℂ)^2)*(M.high ((M.u:ℂ)^(k+4))*v (k+4) false)=0 := by
  have hr := M.mixed ne
  have hv := M.silent hr (hs.zero k) (by omega)
  have h5 : (k+2)%6=5 := by omega
  have h4 : (k+1)%6=4 := by omega
  have h₁ := hs.one k
  rw [hv,M.empty,zero_add] at h₁
  have hm : MidEq M.C M.d ((M.u:ℂ)^(k+2)) ((M.u:ℂ)^(k+1))
      (conj (M.u:ℂ)^(k+1)) (v (k+2) false) (w (k+1)) := by
    apply M.solveMid ne (.inr h4) (hs.zero _) rfl h₁
    · rw [trace,← map_pow,M.turn_five h5,conj_conj,pow_one,pow_one,M.p_half ne]
    rw [trace',← map_pow,M.turn_five h5,conj_conj,pow_one,pow_one,M.q_half ne]
  have hh := congrArg gap (hs.two k)
  simp only [gap_zero,gap_add,gap_scale,M.base_gap] at hh
  rw [M.s_one (.inr h5),sign,ite_eq_left hr,M.mid ne (j:=k+3) (by omega) 0 1 rfl,
    M.gap_early ne h4,M.bottom ne h5 1 1 rfl (hs.zero _),
    M.top ne (by omega) 0 2 rfl (hs.zero _),hv,M.empty,gap_zero] at hh
  refine mid_infer (pow_succ (M.u:ℂ) (k+1)).symm ?_ hm ?_
  · rw [pow_succ _ (k+1),← mul_assoc,mul_comm _ ((M.u:ℂ)^(k+1)),M.mate,one_mul]
  unfold low at hh
  linear_combination hh

theorem late (ne : M.A≠M.B) (hs : M.D.Strand v w y) (hj : j%6=5) :
    other M.C M.d M.u ((M.u:ℂ)^j) * v (j+2) false +
      (((M.u:ℂ)^j)^2*(M.u:ℂ)^6+1)*(M.low ((M.u:ℂ)^j)*v j false)=0 := by
  have hr := M.mixed ne
  have h1 : (j+2)%6=1 := by omega
  have h2 : (j+3)%6=2 := by omega
  have h₁ := hs.one (j+2)
  rw [M.silent hr (hs.zero (j+2+2)) (by omega),M.empty,add_zero] at h₁
  have hm : MidEq M.C (-M.d) ((M.u:ℂ)^(j+2)) ((M.u:ℂ)^(j+3))
      (conj (M.u:ℂ)^(j+3)) (v (j+2) false) (w (j+3)) := by
    apply M.solveMid ne (.inl h2) (hs.zero _) rfl h₁
    · rw [trace,← map_pow,M.turn_one h1,pow_one,pow_one,M.q_half ne];ring
    rw [trace',← map_pow,M.turn_one h1,pow_one,pow_one,M.p_half ne];ring
  have hh := M.strip ne hs hj
  rw [M.gap_late ne h2,high] at hh
  have hu := Circle.coe_ne_zero M.u
  have h₃ : (M.u:ℂ)^(j+3)*(M.u:ℂ)⁻¹ = (M.u:ℂ)^(j+2) := by
    rw [pow_succ _ (j+2),mul_inv_cancel_right₀ hu]
  have h₄ : conj (M.u:ℂ)^(j+3)*(M.u:ℂ)^(j+2) = (M.u:ℂ)⁻¹ := by
    rw [pow_succ _ (j+2),mul_right_comm,mul_comm _ ((M.u:ℂ)^(j+2)),M.mate,one_mul,
      inv_eq_conj (Circle.norm_coe _)]
  have he := mid_infer (R:=M.low ((M.u:ℂ)^j)*v j false) h₃ h₄ hm (by linear_combination hh)
  rw [pow_add (M.u:ℂ) j 2] at he
  rw [← line_eq _ _ _ _ hu]
  have eq : (((M.u:ℂ)^j)^2*(M.u:ℂ)^6+1) =
      (M.u:ℂ)^2*(((M.u:ℂ)^j*(M.u:ℂ)^2)^2+((M.u:ℂ)⁻¹)^2) := by
    field_simp
  rw [eq]
  linear_combination (M.u:ℂ)^2*he

def test (C d u z : ℂ) := line C d u z * other C d u z -
  ((C+d)^2+(C-d)^2*z)*((C-d)^2+(C+d)^2*(z*u^2))*(z^2+u^2)*(z^2*u^6+1)

theorem need (ne : M.A≠M.B) {i} (hi : i ∈ M.active) :
    test M.C M.d M.u (M.phaseAt i)=0 := by
  obtain ⟨v,w,y,hs,hn⟩ := (M.active_iff i).mp hi
  let k := 6*i.val+3
  have hk : k%6=3 := by unfold k;omega
  have hf := M.early ne hs hk
  have hg := M.late ne hs (M.start_mod i)
  let j := M.start i
  have hj : k+2=j := rfl
  rw [show k+4=j+2 from rfl,hj,pow_add (M.u:ℂ) j 2] at hf
  change ¬ (v j false=0 ∧ v (j+2) false=0) at hn
  let z := (M.u:ℂ)^j
  change line M.C M.d M.u z * other M.C M.d M.u z -
    M.low z * M.high (z*(M.u:ℂ)^2) * (z^2+(M.u:ℂ)^2)*(z^2*(M.u:ℂ)^6+1)=0
  change line M.C M.d M.u z * v j false +
    (z^2+(M.u:ℂ)^2)*(M.high (z*(M.u:ℂ)^2)*v (j+2) false)=0 at hf
  change other M.C M.d M.u z * v (j+2) false +
    (z^2*(M.u:ℂ)^6+1)*(M.low z*v j false)=0 at hg
  by_cases hx : v j false=0
  · apply mul_right_cancel₀ ((not_and.mp hn) hx)
    linear_combination line M.C M.d M.u z*hg - (z^2*(M.u:ℂ)^6+1)*M.low z*hf
  apply mul_right_cancel₀ hx
  linear_combination other M.C M.d M.u z*hf - (z^2+(M.u:ℂ)^2)*M.high (z*(M.u:ℂ)^2)*hg

end Hepta.Mirror.Hex

