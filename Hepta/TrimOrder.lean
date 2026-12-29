module
public import Hepta.HalfStep

@[expose] public section
noncomputable section
namespace Hepta.Mirror.Frame
open Complex Jet
open scoped ComplexConjugate

open Gr Finset
variable (F : Frame) {j k : ℕ}

theorem scale_flip (hd : F.h ∣ j*42) (hu : ¬F.m ∣ j*42) (ht : F.m ∣ j*84) :
    ∀ i, (F.u i^j)^43 = (-1 : Circle) * F.u i^j := by
  intro i
  have he : F.u i^(j*42) ≠ 1 := by
    intro h
    exact hu (F.period_iff.mpr fun l => by rw [← F.flat.mp hd l,F.flat.mp hd i,h])
  have hh := F.period_iff.mp ht i
  have hw : ((F.u i^(j*42):Circle):ℂ)^2 = 1 := by
    rw [← Circle.coe_pow,← pow_mul,Nat.mul_assoc,hh,Circle.coe_one]
  have he' : F.u i^(j*42) = -1 := by
    apply Circle.ext
    rw [Circle.coe_neg,Circle.coe_one]
    exact (sq_eq_one_iff.mp hw).resolve_left (fun e => he (Circle.ext e))
  rw [pow_succ,← pow_mul,he']

theorem order42_of_seven (hs : F.D.Sing j) (ha : ¬F.D.agrees j) (hk : F.D.agrees (7*j)) :
    F.m ∣ j*42 := by
  by_contra hn
  have hd : F.h ∣ j*42 := by
    have he := F.six hk
    rwa [show 7*j*6=j*42 by omega] at he
  have ht := F.order84 hs ha
  have he := F.scale_flip hd hn ((at_dvd F.mpos).mp ht)
  have h' := F.singular.mp (F.action hs ((by decide : Nat.Coprime 43 84).coprime_dvd_right ht))
  rw [F.scale_factor he,F.scale_factor he,Circle.coe_neg,Circle.coe_one,neg_one_mul,neg_one_mul] at h'
  obtain ⟨i,hi⟩ := F.common_real (opposition (F.singular.mp hs) h' (mt F.eq_parts.mpr ha)) ha hk
  apply hn
  apply F.period_iff.mpr
  intro l
  rw [← F.flat.mp hd l,F.flat.mp hd i,show j*42=7*j*2*3 by omega,pow_mul,hi,one_pow]

theorem sharp_order (hs : F.D.Sing j) (ha : ¬F.D.agrees j) :
    atOrder F.m j ∣ 42 ∨ atOrder F.m j = 28 := by
  by_cases h : F.D.Sing (7*j)
  · exact .inl ((at_dvd F.mpos).mpr (F.order42_of_seven hs ha (F.agrees_seven h (dvd_mul_right ..))))
  obtain ⟨n,hn,he⟩ := F.spikes
  have e := (he j hs).resolve_left h
  rw [e]
  exact hn.imp dvd_of_eq id

end Hepta.Mirror.Frame

