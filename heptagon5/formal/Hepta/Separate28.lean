module
public import Hepta.TraceBridge

@[expose] public section
noncomputable section
namespace Hepta.Mirror.Frame
open Complex Jet
open scoped ComplexConjugate

open Gr Finset
variable (F : Frame) {j k : ℕ}

open Num
variable {F} {n : ℕ}

namespace Side
variable (p : Side F)

include p in
theorem clash (h : F.Out (j*3) 28) (t : F.Out (j*2) 42) : False := by
  have hm : F.D.agrees (7*(j*2)) := by
    apply t.mul7
    obtain ⟨n,_,e⟩ := F.spikes
    have he := (e _ h.singular).resolve_left h.fails28
    exact (e _ t.singular).resolve_right (by rw [t.order,← he,h.order];decide)
  obtain ⟨hx,hy,hz⟩ := p.reduced28 h
  have he (i) (h₁ : ((F.u i:ℂ)^(j*3))^7=1) : ((F.u i:ℂ)^(j*2))^21=1 := by
    rw [← pow_mul,show j*2*21=j*3*7*2 by omega,pow_mul,pow_mul,h₁,one_pow]
  have ht : ((F.u p.z:ℂ)^(j*2))^6=1 := by
    rw [← pow_mul,show j*2*6=j*3*4 by omega,pow_mul,hz]
  have hu (i) : (F.u i:ℂ)^(j*2)*conj ((F.u i:ℂ)^(j*2))=1 := by
    rw [← inv_eq_conj (by rw [norm_pow,Circle.norm_coe,one_pow])]
    exact mul_inv_cancel₀ (pow_ne_zero _ (Circle.coe_ne_zero _))
  have hh := p.match_iff.mp hm
  rw [Nat.mul_comm 7] at hh
  have hw := p.sing (t.action (by decide : Nat.Coprime 29 42))
  rw [pow_mul _ (j*2),pow_mul _ (j*2),pow_mul _ (j*2)] at hh hw
  obtain ⟨a,b⟩ := Trace42.bridge (he _ hx) (he _ hy) ht (hu _) (hu _) (hu _)
    (p.no_minus t.singular) hh (p.sing t.singular) hw
  have hl : F.m ∣ j*2*6 :=
    p.period_test (by rw [pow_mul,a]) (by rw [pow_mul,b]) (by rw [pow_mul,ht])
  rw [← at_dvd F.mpos,t.order] at hl
  exact (by decide : ¬42 ∣ 6) hl

end Side

theorem sep28_42 (h : F.has 28) (k : F.has 42) : False := by
  have hd : 84 ∣ F.m := Nat.lcm_dvd h.dvd k.dvd
  obtain ⟨j,hj⟩ := hd
  rw [mul_comm] at hj
  have ht := h.canon (k:=j*3) (by rw [hj,Nat.mul_assoc])
  obtain ⟨p⟩ := F.side (ht.mixed ht.fails28)
  exact p.clash ht (k.canon (by rw [hj,Nat.mul_assoc]))

end Hepta.Mirror.Frame

