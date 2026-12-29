module
public import Hepta.ShiftedDet
public import Hepta.SmallOrbit

@[expose] public section
noncomputable section
namespace Hepta.Mirror.Frame
open Complex Jet
open scoped ComplexConjugate

open Gr Finset
variable (F : Frame) {j k : ℕ}

variable {x y d : ℕ}

theorem same_index_le (hxy : x ≤ y) (he : ∀ i, (F.u i^j)^x = (F.u i^j)^y) :
    x ≡ y [MOD atOrder F.m j] := by
  rw [Nat.modEq_iff_dvd' hxy,at_dvd F.mpos,F.period_iff]
  intro i
  rw [pow_mul,← mul_right_cancel_iff (a := (F.u i^j)^x),one_mul,← pow_add,Nat.sub_add_cancel hxy,he]

theorem same_index (he : ∀ i, (F.u i^j)^x = (F.u i^j)^y) :
    x ≡ y [MOD atOrder F.m j] := by
  rcases le_total x y with h|h
  · exact F.same_index_le h he
  exact (F.same_index_le h fun i => (he i).symm).symm

theorem proportional (hd : F.h ∣ j*d) (hx : x ≡ 1 [MOD d]) :
    ∃ z : Circle, ∀ i, (F.u i^j)^x = z * F.u i^j := by
  refine ⟨(F.u 0^j)^x / F.u 0^j, fun i => ?_⟩
  have hr : (F.u i^j / F.u 0^j)^d = 1 := by
    rw [div_pow,← pow_mul,← pow_mul,F.flat.mp hd i,div_self']
  have hw := pow_eq_pow_of_modEq hx hr
  rw [div_pow,pow_one,div_eq_div_iff_mul_eq_mul] at hw
  rw [div_mul_eq_mul_div,← mul_right_cancel_iff (a := F.u 0^j),div_mul_cancel,mul_comm _ (F.u i^j)]
  exact hw

theorem action (hs : F.D.Sing j) (hx : x.Coprime (atOrder F.m j)) :
    F.D.Sing (j*x) := by
  have ha (i) : Num.raise F.D.values j i ^ atOrder F.m j = 1 := F.D.at_pow F.mpos j i
  simpa only [Diagram.Sing,Num.sqSum,Num.raise,← pow_mul] using Num.sq_aut (at_pos F.mpos j) hx ha hs

theorem scale_factor {z : Circle} (he : ∀ i, (F.u i^j)^x = z * F.u i^j) (b) :
    F.component (j*x) b = (z:ℂ)*F.component j b := by
  rw [component,component,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  split
  · rw [← Circle.coe_pow,pow_mul,he,Circle.coe_mul,Circle.coe_pow]
  rw [mul_zero]

theorem orbit (hs : F.D.Sing j) (ha : ¬F.D.agrees j) (hd : F.h ∣ j*d)
    (hx : x.Coprime (atOrder F.m j)) (hc : x ≡ 1 [MOD d])
    (hn : ¬ x ≡ 1 [MOD atOrder F.m j]) :
    ∀ i, ((F.u i:ℂ)^j)^x = (conj (F.component j false-F.component j true) /
      (F.component j false-F.component j true)) * (F.u i:ℂ)^j := by
  obtain ⟨z,hz⟩ := F.proportional hd hc
  have h := F.singular.mp (F.action hs hx)
  rw [F.scale_factor hz,F.scale_factor hz] at h
  have hnz : (z:ℂ) ≠ 1 := by
    intro he
    have he' : z=1 := Circle.ext he
    apply hn
    apply F.same_index
    intro i
    rw [hz,he',one_mul,pow_one]
  have he := (rescale (F.singular.mp hs) (mt F.eq_parts.mpr ha) z h).resolve_left hnz
  intro i
  rw [← Circle.coe_pow,← Circle.coe_pow,hz,Circle.coe_mul,he]

end Hepta.Mirror.Frame

